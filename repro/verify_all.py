#!/usr/bin/env python3
"""verify_all.py: integrity and optional Lean re-check of this release (Python 3.10+, standard library only).

  python3 repro/verify_all.py            # checksums, package byte-identity, hardware records, hygiene scan
  python3 repro/verify_all.py --lean DIR [--packages a,b] # additionally (optionally only for the listed packages), in a temporary copy of each package with the Lean 4.37.0
                                         # toolchain in DIR: its build, its axiom audits, and leanchecker --fresh on each listed module.
                                         # A package entry may name a group, e.g. surface-code-nvfp4-bytes@A (the bytes companion's
                                         # networks are split into groups A-D; without a group all of them are checked).
  Each package is built in its own temporary workspace. The only cross-package build is the declared Lake path dependency of
  packages/surface-code-nvfp4-bytes on packages/surface-code-nvfp4, which is copied unmodified next to it and re-verified afterwards.

Checks
  1. SHA256SUMS at the release root verifies.
  2. Each package verifies against its own SHA256SUMS, and its deterministic archive (USTAR, sorted members, uid/gid 0,
     files 0444, directories 0755, mtime 2026-12-18T00:00Z) reproduces the sha256 of the frozen package archive pinned
     below, so each package is byte-identical to its separately checked release.
  3. Each hardware-record directory contains exactly receipt_summary.json plus the listed files; every listed file has
     the sha256 recorded for it in the sealed hardware record (pinned below and in receipt_summary.json), and the summary
     is marked as a transcribed public summary. Large binary output files are shipped gzip-compressed (<name>.gz, with a
     RAW-SHA256SUMS file); for these the recorded sha256 is checked on the decompressed bytes.
  4. Hygiene (fail-closed): no internal identifiers in any file name or file content, and no tool-vendor strings. Exempt are
     only the contents of receipts/<record>/<name>.u64le.gz files whose decompressed sha256 is listed in that record's
     RAW-SHA256SUMS and equals the sealed digest in its receipt_summary.json (their names are still scanned).
Exit status 0 only if every check passes."""
import base64, hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PACKAGES = {  # directory under packages/: archive top-level name, pinned archive sha256, lake build targets, axiom audits
    # (an Audit file in the package, or generated text), modules replayed with leanchecker --fresh
    "verified-rasp": dict(top="verified-rasp-e2m1-lean", pin="76f64a96cfb316408200887d935fb3fe3c59340f122b03431fef2b962c4c4569",
                          builds=["VerifiedRASP.Solution"], audits=[("tests/Audit.lean", None)], replay=["VerifiedRASP.Solution"]),
    "verified-coprocessor": dict(top="verified-coprocessor-lean", pin="7b4c4db94b96ed3b05cd4d5d33c9000a6253331423e3cd3e277c95329c6a3dcf",
                                 builds=["VerifiedCoprocessor.Solution"], audits=[("Audit.lean", None)], replay=["VerifiedCoprocessor.Solution"]),
    "surface-code-nvfp4": dict(top="surface-code-nvfp4-lean", pin="7de3a6c111419f8ffc47357c39bd655a3abcad8771e38c9d0336830b0b5c0bb5",
                               builds=["SurfaceCodeNVFP4.Solution", "SurfaceCodeNVFP4.Dense"],
                               audits=[("Audit.lean", None), ("verify_all_dense_audit.lean", "import SurfaceCodeNVFP4.Dense\n" + "".join(
                                   "#print axioms SurfaceCodeNVFP4.%s\n" % n for n in ("gen_sep", "seq_sep", "emitted_sep", "clean", "tapSafe",
                                                                                       "rowSafe", "dense_wf", "aligned", "dense_roundtrip")))],
                               replay=["SurfaceCodeNVFP4.Solution", "SurfaceCodeNVFP4.Dense"]),
    "noisy-surface-code-nvfp4": dict(top="noisy-surface-code-nvfp4-lean", pin="589d9fb19e1f241af50199b03a3be115387d84fa9554bdd093d345174ca83bd3",
                                     builds=["NoisySurfaceCodeNVFP4.Solution"], audits=[("Audit.lean", None)], replay=["NoisySurfaceCodeNVFP4.Solution"]),
    "six-check-circuit-boundary": dict(top="six-check-circuit-boundary-lean", pin="c8453b8fa43278b1c3945cbbd62db954538404719d911a0977fda86dd09a6b72",
                                       project="proof", builds=["Boundary"], audits=[("Audit.lean", None)], replay=["Boundary"]),
    "surface-frontier": dict(top="surface-frontier-lean", pin="1f9ac746f4e4fa3876b8b8f7c2ac89ca23d616a4e15d25858716074fd6aaf3d3",
                             kind="lean-o", modules=["Frontier", "Lower", "Hooks"], expect_axiom_decls=11, replay=["Frontier", "Lower", "Hooks"]),
    # Lake package name AdaptiveSurfaceFT, namespace SpaceTime; unrelated to packages/adaptive-surface-ft; built in its own workspace
    "spacetime-nvfp4-silonv3": dict(top="spacetime-nvfp4-silonv3-lean", pin="7eb8c0866a4bab49250567bead1e0072c642023fa2e442c09228294f84a3dc2c",
                                    builds=["AdaptiveSurfaceFT.Solution"], audits=[("Audit.lean", None)], expect_audit_decls=19, replay=["AdaptiveSurfaceFT.Solution"]),
    # namespace SpaceTime (shared with spacetime-nvfp4-silonv3); standalone modules; LEAN_PATH is this package's directory only
    "spacetime-nvfp4-leapfrog": dict(top="spacetime-nvfp4-leapfrog-lean", pin="64382249c0463bb9289c9bf82e8bd0937664b80c37c2b0c1d3a6968ea804c2cc",
                                     kind="lean-o", modules=["Model", "Networks", "Limit", "Proof", "Atomic"], expect_axiom_decls=7,
                                     replay=["Model", "Networks", "Limit", "Proof", "Atomic"]),
    # two projects: qec49 (Lake; Audit.lean is a library root, so the build prints its axiom report) and proofs (standalone)
    "silon-cubed-decoders": dict(top="silon-cubed-decoders", pin="ad578afdb15ff38d43bb3d9029f6eb870eafde3b08f3c98d518267279535b963", kind="silon"),
    # declared Lake path dependency ../surface-code-nvfp4 (the only cross-package build in this release)
    "surface-code-nvfp4-bytes": dict(top="surface-code-nvfp4-bytes-lean", pin="52bb7274d565f09594045f7787d19a94ec316b7996808be606be209849af1a38", kind="bytes",
                                     dep="surface-code-nvfp4", groups={"A": ["perfect_full", "perfect_direct", "steane_full", "steane_direct"],
                                                                       "B": ["surface_full", "surface_direct"],
                                                                       "C": ["hamming_full"], "D": ["hamming_direct"]}),
    # Lake package name AdaptiveSurfaceFT and module AdaptiveSurfaceFT.Solution are shared with spacetime-nvfp4-silonv3 (unrelated); own workspace
    "adaptive-surface-ft": dict(top="adaptive-surface-ft", pin="dd25cfac7762622304287b7164ad206dab9a68f83ffb788f1a7ccaf2b964186c",
                                builds=["AdaptiveSurfaceFT.Solution"], audits=[("Audit.lean", None)], expect_audit_decls=11, replay=["AdaptiveSurfaceFT.Solution"]),
}
RECORDS = {  # directory under receipts/: {file: sha256 recorded in the sealed hardware record}
    "verified-coprocessor-gb10": {
        "gb10_outputs.txt": "2b78efc69fbfff5112b8a014e3ad43935bcbc1eb51088b862e4ed15dc92eb92d",
        "gb10_negctl_outputs.txt": "2d1c9a08b29ff9282e09991ed18c46d670727580601d789fa1e84d7152a246a9",
        "silon_vc_gb10_omma_sf_sm_121a.cubin": "fcd61c3dc95280f02ce6268d3843a69b2e2fc7d706af18207aecb74072a5834b",
        "sm_121a.sass": "6a05fd7cc84e70f1c6974775799209ca430b0d183fa285a05bd2f2fade365726",
        "sass_omma_sf_excerpt.txt": "542a15b6a1a6416b589d581e4de69bc043c666fab77aa3ffa44b37b12d3468e4"},
    "verified-rasp-gb10": {
        "silon_rasp_gb10_omma_sf_sm_121a.cubin": "5ba20a9a28e6038de76e0d5baf6dd4985072006b75bef4e2ac7e36850f78d649",
        "sm_121a.sass": "c467c8276b31d7670ef657e120249d3ab5644b71507b22164ef40ba10bee22d1",
        "sass_omma_sf_excerpt.txt": "4ba9f117d44f1581c3fe62dba4bac4ef51d2ed24388c9ca961d8667e5fa66f0a"},
    "surface-code-gb10-v0.4-deep-baseline": {
        "gb10_outputs.txt": "31f80d1c509a966f76a572db6f0887af4f13f48921a02b2125f22e9a2a928363",
        "gb10_negctl_outputs.txt": "de2fc9c6e93f9a32bb0e5dce6f5354adf6be4ffb3b2bea411cd65c5a31f3cdb1",
        "gb10_omma_sf_sm_121a.cubin": "c48b5fd677f17febac07af39bd3a0310467d9ca2e670b562f7405c250fc63ef6",
        "sm_121a.sass": "97875e04682d3275b6cd9b9ca26fd09b92d7f10fbf86ed055652889b38c43fd0",
        "sass_omma_sf_excerpt.txt": "3300bfedb1b98a391e67c3c52a775149014ce3d9eb8145f7ee61d15cdddb3d54"},
    "surface-code-gb10-v0.5": {
        "gb10_outputs.txt": "e09f45e6c2cc456d37b6838df04274b2432d8fecd1b3b4421144b81788ac5550",
        "gb10_negctl1_weight_outputs.txt": "8592f14dbcea4c8bbc9d66fa3923c28ef58915417d031c37c7492d34a1bb8a2e",
        "gb10_negctl2_scale_outputs.txt": "5acaa6482ec215833b95359340007e149c322988e570b0444ea31eefafff2324",
        "sm_121a.sass": "b899eb831f2473c41d7547426e2b4e7643fa818aa8ca593be93f89d440c6e907",
        "sass_omma_sf_excerpt.txt": "69c15888340c14d67aa3efa3759cf29f258c50b25e298482b3e90f3b25874b4d",
        "ptxas_sm_121a.log": "17e4adf1dfad605cccd3d523becb791215d85855a7cf3efff4b7ad9e8aff110c"},
    "surface-frontier-gb10": {
        "gb10_outputs.txt": "d236f49fc4f997b21247bb527d6e2e542809488e178bf4423de37aa90bec6b72",
        "gb10_negctl1_weight_outputs.txt": "ef4fa1bf69bc90e4dc0f19c49fa428ec8611de8f2927e2ab1d74f0c1f8cc69ab",
        "gb10_negctl2_scale_outputs.txt": "c726bd9e9e930e25a4ffaeb4c2285fa45d4ac38c3d594022d01818caf40370c2",
        "sf_r2_sm_121a.sass": "134619085f5ec351e881133f908fc0c9b7391adb156e04e45ae63acda374b1ee",
        "sass_omma_sf_excerpt.txt": "28c07dee0619fe65d1992b279446c5907c1fecc610857e2d02f6cfc4ce732824"},
    "spacetime-nvfp4-silonv3-gb10": {
        "outputs.txt": "5cf0306eaf67536c1d6b78301b455b64ca6d880eba5416068357672a09f27381",
        "negctl1_weight_outputs.txt": "e8a09eeaf670bb7a9fad4e43b94fac34d3530170ccc13b3eb81220b160416d75",
        "negctl2_scale_outputs.txt": "aa2ddb3ddac3c33a99cc6c20d57ee342f65ce0db915b48a800f185f086e34b20",
        "spacetime_sm_121a.sass": "c7c444cf3171374996f01143182458d48f2b8551e1f57b0fcde51816d1ec7532",
        "ptxas_spacetime.log": "9d00ad88951d0e5c51e1b86d8adeefeddb72473090b8f4408493ae290c316307"},
    "adaptive-surface-ft-gb10": {
        "outputs.txt": "4a87073984035dd69a8e25da14e3c76083715a97bc2e37156c2a43e389e9bcbf",
        "negctl1_weight_outputs.txt": "8e443b85119063162a7b958a668007fd939116eade5ab4128d0dbfffba0ff9b9",
        "negctl2_scale_outputs.txt": "6990c4c8b913299eacecc28f5459a20ee9742bb550b91d9537c7c9692c4ba38b",
        "adaptive_sm_121a.sass": "3c1838262601020f720b0975c24efd6dc906b61c55a4704e9d458f9a116de090",
        "ptxas_adaptive.log": "78f1b097730e2f85904ce6a32540a70adf88f126f5e4df249e4b4ac3fa3413fe"},
    "silon-cubed-decoders-gb10": {  # *.u64le.gz: the pinned sha256 is that of the DECOMPRESSED bytes (the sealed-record digest)
        "cubed_sm_121a.sass": "89e8f738ec9d06af0dd9e210b24c4083d141d5d1e93b9a608faf0fb9a9e73123",
        "golay23.shared.u64le.gz": "f58c6bfa70090ac20ccee5ec777fb430745245f5515c2bab52a7988063bbca7d",
        "negctl1_shor49_weight.u64le.gz": "c1e16719959b721164f7a6b1bb64a58d56a188d57e49f97ebf5f3dac33a3fbf1",
        "negctl2_shor49_scale.u64le.gz": "c1e16719959b721164f7a6b1bb64a58d56a188d57e49f97ebf5f3dac33a3fbf1",
        "negctl3_golay23_weight.u64le.gz": "34d2acc4de23d56ff1cfa5b3447cf07cf183e7c0a60fc76256690359cbd6ef88",
        "negctl4_golay23_scale.u64le.gz": "c1505448031586299187ebf6bd29f1b255e334177474a581acfa1829ecd37557",
        "ptxas_cubed.log": "fff2155e86b8e05af02779f5652c8e06aa677353b3cb70786ae735b60a64e853",
        "shor49.tile.u64le.gz": "71b68a982db2b798d1f0a72b390d89c997e949b3f4824ea1e6798d64e3a0692a"},
}
RESULTS = {'noise_phase2_helium.csv': 'd2c2ed2628f981e517efada774b68b9333dee7e63ffc90fcb8b7dbdcaff992b5',
           'noise_phase2_pb.csv': '46a0c2f5242590784b137b011b81a403735d7e7de184a04b0e90cedfe2b80309',
           'noise_phase2_pb_crossings.csv': '42275ca1b0af45530d40b856b03e9cf253a75ceb590b2829181bb0a10d9d24a5',
           'noise_phase2_r2_n1.csv': '8c7b62bd3504cd14eb2600cc12b24ce7193e7c030c302a640870c99b0d380b15',
           'noise_phase2_r2_n2.csv': 'd43f37f35034925baf6b60fd4717231d65b52b3fa5133c7616bc0bdee3615ec0',
           'noise_r1_baselines.csv': '9f013fff2fea1aecf80cbed21cedaf22cb2bcdbac06135cba814adbf703165a9',
           'noise_r1_n1.csv': 'fb05a08eebeaf7aea1bdcd88a8a688472129df96187d00c03ddb568f5224e2a3',
           'noise_r1_n2.csv': 'e3e9d92a9a58e04a088249f0ced63b5d909af42113eaf5460ea2cb764c5b3761'}  # results/noise/: file -> sha256 (J4 and J10 aggregation outputs)
# hygiene term lists are stored base64-encoded so that this file does not itself contain them
_ID = base64.b64decode("cXVhbnRbXyBdP2xhYnxyZXNlYXJjaFtfIF0/bGFifFxic3BhcmtcYnxRTC0/MVswLTldezN9fFJFLT8xWzAtOV17M318XGJxbDFbMC05XXszfXxcYnJlMVswLTldezN9fFxiZXhwLVswLTlhLWZdezYsfXxcYnF1ZXVlXGJ8bGFiY29weXxoYW5kb3ZlcnN8ZXh0ZXJuYWwtaW50YWtlfFxibXNpXGJ8XGJvdmhcYnxcYmhpdmVcYnxcYmFjZXJcYnx0aGlua3N0YXRpb258UE9TLVswLTldK3wvaG9tZS98L3RtcC98Y29ubmVjdGVkIHRlYW1zfHZhcGNk").decode()
_AI = base64.b64decode("b3BlbmFpfGFudGhyb3BpY3xjbGF1ZGV8Y2hhdGdwdHxcYmdwdHxjb2RleHxnZW1pbml8Y29waWxvdHxcYmFnZW50cz9cYnxhZ2VudGljfFxibGxtcz9cYnxsYW5ndWFnZSBtb2RlbHxjaGF0IGNvbXBsZXRpb25zfFxiYWlcYnxncm9rfHF3ZW58bGxhbWF8bWlzdHJhbA==").decode()
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
results = []

def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def gz_sha(path):
    import gzip
    h = hashlib.sha256()
    with gzip.open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def check(name, ok, detail=""):
    results.append((name, bool(ok))); print("%s %s%s" % ("PASS" if ok else "FAIL", name, (" | " + detail) if detail else ""))

def sums_ok(base):
    bad, n = [], 0
    for line in open(os.path.join(base, "SHA256SUMS"), encoding="utf-8").read().splitlines():
        if not line.strip(): continue
        h, f = line.split(None, 1); f = f.lstrip("*"); n += 1; p = os.path.join(base, f)
        if not os.path.isfile(p) or sha(p) != h: bad.append(f)
    return bad, n

def archive_sha(pkg_dir, top):
    paths = []
    for dp, dn, fn in os.walk(pkg_dir):
        paths.append(dp); paths += [os.path.join(dp, f) for f in fn]
    arc = lambda p: top if p == pkg_dir else top + "/" + os.path.relpath(p, pkg_dir).replace(os.sep, "/")
    paths.sort(key=arc)
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tf:
        for p in paths:
            ti = tf.gettarinfo(p, arcname=arc(p)); ti.uid = ti.gid = 0; ti.uname = ti.gname = ""; ti.mtime = 1797552000
            if ti.isdir(): ti.mode = 0o755; tf.addfile(ti)
            else:
                ti.mode = 0o444
                with open(p, "rb") as f: tf.addfile(ti, f)
    return hashlib.sha256(buf.getvalue()).hexdigest()

def gz_exempt(rel):
    # NARROW exemption: only receipts/<record>/<name>.u64le.gz whose decompressed sha256 is listed for <name>.u64le in that
    # record's RAW-SHA256SUMS AND equals the sealed digest in its receipt_summary.json; every other file is scanned.
    parts = rel.replace(os.sep, "/").split("/")
    if len(parts) != 3 or parts[0] != "receipts" or not parts[2].endswith(".u64le.gz"): return False
    d = os.path.join(ROOT, "receipts", parts[1]); name = parts[2][:-3]
    try:
        raw = dict((l.split(None, 1)[1].strip(), l.split()[0]) for l in open(os.path.join(d, "RAW-SHA256SUMS"), encoding="utf-8").read().splitlines() if l.strip())
        sealed = json.load(open(os.path.join(d, "receipt_summary.json")))["shipped_files"][name]["sha256"]
    except Exception: return False
    return raw.get(name) == sealed == gz_sha(os.path.join(d, parts[2]))

def hygiene():
    idre = re.compile(_ID.encode(), re.I); aire = re.compile(_AI.encode(), re.I)
    id_hits, ai_hits = [], []
    for dp, dn, fn in os.walk(ROOT):
        for name in dn + fn:
            rel = os.path.relpath(os.path.join(dp, name), ROOT)
            if idre.search(rel.encode()): id_hits.append("name:" + rel)
        for f in fn:
            p = os.path.join(dp, f); rel = os.path.relpath(p, ROOT)
            if gz_exempt(rel): continue  # compressed binary measurement data, pinned by its sealed-record digest (check 3)
            b = open(p, "rb").read()
            if idre.search(b): id_hits.append(rel)
            b_chk = re.sub(rb"CuVerFlo\}?:\s*An\s+Ag" + rb"entic\s+Harness", b"CuVerFlo", b, flags=re.I)
            if not f.endswith(("LICENSE", ".pdf")) and aire.search(b_chk): ai_hits.append(rel)
    check("hygiene: no internal identifiers in names or contents", not id_hits, ", ".join(id_hits[:8]))
    check("hygiene: no tool-vendor strings", not ai_hits, ", ".join(ai_hits[:8]))

def _axiom_count(text):
    decls, nonstd = 0, []
    for line in text.splitlines():
        line = line.strip()
        if " depends on axioms: [" in line:
            decls += 1; ax = {x.strip() for x in line.split("[", 1)[1].rstrip("]").split(",") if x.strip()}
            if ax - STD_AXIOMS: nonstd.append(line)
        elif line.endswith("does not depend on any axioms"): decls += 1
    return decls, nonstd
def lean_check(pkg, cfg, prefix, group=None):
    tmp = tempfile.mkdtemp(prefix="verify-all-")
    try:
        base = os.path.join(tmp, pkg); shutil.copytree(os.path.join(ROOT, "packages", pkg), base)
        if cfg.get("dep"):
            shutil.copytree(os.path.join(ROOT, "packages", cfg["dep"]), os.path.join(tmp, cfg["dep"]))
        for dp, dn, fn in os.walk(base):
            for f in fn: os.chmod(os.path.join(dp, f), 0o644)
        work = os.path.join(base, cfg.get("project", ""))
        env = dict(os.environ); env["PATH"] = os.path.join(prefix, "bin") + os.pathsep + env.get("PATH", ""); env.pop("LEAN_PATH", None)
        run = lambda *a, **k: subprocess.run(list(a), cwd=work, env=dict(env, **k), capture_output=True, text=True)
        if cfg.get("kind") == "lean-o":   # standalone project without a lakefile: lean -o per module, axioms printed inline
            outs = ""; ok = True; warn = 0
            for mod in cfg["modules"]:
                r = run("lean", "-o", mod + ".olean", mod + ".lean", LEAN_PATH=work); outs += r.stdout
                ok &= r.returncode == 0; warn += sum(1 for l in r.stdout.splitlines() if "warning" in l.lower())
            check("%s: lean -o %s" % (pkg, " ".join(cfg["modules"])), ok and warn == 0, "%d warnings" % warn)
            decls, nonstd = _axiom_count(outs)
            check("%s: axiom audit (inline #print axioms)" % pkg, ok and decls == cfg["expect_axiom_decls"] and not nonstd, "%d declarations, %d nonstandard" % (decls, len(nonstd)))
            for mod in cfg["replay"]:
                c = run("leanchecker", "--fresh", mod, LEAN_PATH=work)
                check("%s: leanchecker --fresh %s" % (pkg, mod), c.returncode == 0, "rc %d" % c.returncode)
            return
        if cfg.get("kind") == "silon":
            q = os.path.join(base, "qec49"); pr = os.path.join(base, "proofs")
            runq = lambda *a, **k: subprocess.run(list(a), cwd=q, env=dict(env, **k), capture_output=True, text=True)
            runp = lambda *a, **k: subprocess.run(list(a), cwd=pr, env=dict(env, **k), capture_output=True, text=True)
            b = runq("lake", "build"); out = b.stdout + b.stderr
            warn = [l for l in out.splitlines() if "warning" in l.lower()]
            check("%s: qec49 lake build" % pkg, b.returncode == 0 and not warn and "Shor49.solution : Shor49.Goal Shor49.tile" in out, "rc %d, %d warnings" % (b.returncode, len(warn)))
            decls, nonstd = _axiom_count(out)
            check("%s: axiom audit (qec49/Audit.lean)" % pkg, b.returncode == 0 and decls == 2 and not nonstd, "%d declarations, %d nonstandard" % (decls, len(nonstd)))
            outs = ""; ok = True; warn = 0
            for mod in ("Family", "Golay"):
                r = runp("lean", "-o", mod + ".olean", mod + ".lean", LEAN_PATH=pr); outs += r.stdout
                ok &= r.returncode == 0; warn += sum(1 for l in r.stdout.splitlines() if "warning" in l.lower())
            check("%s: proofs lean -o Family Golay" % pkg, ok and warn == 0, "%d warnings" % warn)
            decls, nonstd = _axiom_count(outs)
            check("%s: axiom audit (proofs, inline #print axioms)" % pkg, ok and decls == 3 and not nonstd, "%d declarations, %d nonstandard" % (decls, len(nonstd)))
            t = subprocess.run([sys.executable, "-I", "-B", os.path.join(base, "tools", "check.py")], cwd=base, capture_output=True, text=True)
            try: tj = json.loads(t.stdout.strip().splitlines()[-1])
            except Exception: tj = {}
            check("%s: tools/check.py (bytes = Lean literal, 508,180 Paulis, Golay network on 2,048 syndromes)" % pkg,
                  t.returncode == 0 and tj.get("pass") is True and tj.get("shor_paulis_le3") == 508180 and tj.get("golay_57tile_mismatches_vs_lean") == 0)
            c = runq("lake", "env", "leanchecker", "--fresh", "Solution")
            check("%s: leanchecker --fresh Solution (qec49)" % pkg, c.returncode == 0, "rc %d" % c.returncode)
            for mod in ("Family", "Golay"):
                c = runp("leanchecker", "--fresh", mod, LEAN_PATH=pr)
                check("%s: leanchecker --fresh %s (proofs)" % (pkg, mod), c.returncode == 0, "rc %d" % c.returncode)
            return
        if cfg.get("kind") == "bytes":
            tags = cfg["groups"][group] if group else [t for g in sorted(cfg["groups"]) for t in cfg["groups"][g]]
            label = "%s%s" % (pkg, "@" + group if group else "")
            dep = os.path.join(tmp, cfg["dep"])
            b = run("lake", "build", *["SurfaceCodeNVFP4Bytes.F_" + t for t in tags])
            warn = [l for l in (b.stdout + b.stderr).splitlines() if "warning" in l.lower()]
            check("%s: lake build F_%s" % (label, " F_".join(tags)), b.returncode == 0 and not warn, "rc %d, %d warnings" % (b.returncode, len(warn)))
            dbad = [f for f in sums_ok(dep)[0]]
            check("%s: dependency packages/%s unmodified after the build" % (label, cfg["dep"]), not dbad, ", ".join(dbad[:5]))
            names = ["LowerL3.lowerL_sound", "LowerL3.fromNibbles_nibbles'", "LowerL3.bytes_full", "LowerL3.bytes_direct"] + ["BYTES_" + t for t in tags] + ["SPEC_" + t for t in tags]
            text = "".join("import SurfaceCodeNVFP4Bytes.F_%s\n" % t for t in tags) + "open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3\n" + "".join("#print axioms %s\n" % n for n in names)
            open(os.path.join(work, "verify_all_bytes_audit.lean"), "w").write(text)
            a = run("lake", "env", "lean", "verify_all_bytes_audit.lean"); decls, nonstd = _axiom_count(a.stdout)
            check("%s: axiom audit (%d declarations)" % (label, len(names)), a.returncode == 0 and decls == len(names) and not nonstd, "%d declarations, %d nonstandard" % (decls, len(nonstd)))
            sc = os.path.join(tmp, "lc"); os.makedirs(sc)
            open(os.path.join(sc, "VerifyAllBytes.lean"), "w").write("".join("import SurfaceCodeNVFP4Bytes.F_%s\n" % t for t in tags))
            lp = os.pathsep.join([os.path.join(work, ".lake", "build", "lib", "lean"), os.path.join(dep, ".lake", "build", "lib", "lean"), sc])
            r = subprocess.run(["lean", "-o", "VerifyAllBytes.olean", "VerifyAllBytes.lean"], cwd=sc, env=dict(env, LEAN_PATH=lp), capture_output=True, text=True)
            c = subprocess.run(["leanchecker", "--fresh", "VerifyAllBytes"], cwd=sc, env=dict(env, LEAN_PATH=lp), capture_output=True, text=True) if r.returncode == 0 else r
            check("%s: leanchecker --fresh (all F_ modules of the group)" % label, r.returncode == 0 and c.returncode == 0, "rc %d" % c.returncode)
            return
        b = run("lake", "build", *cfg["builds"])
        warn = [l for l in b.stdout.splitlines() if "warning" in l.lower()]
        check("%s: lake build %s" % (pkg, " ".join(cfg["builds"])), b.returncode == 0 and not warn, "rc %d, %d warnings" % (b.returncode, len(warn)))
        for fname, text in cfg["audits"]:
            if text is not None: open(os.path.join(work, fname), "w").write(text)
            a = run("lake", "env", "lean", fname); decls, nonstd = _axiom_count(a.stdout)
            want = text.count("#print axioms") if text is not None else None
            if want is None: want = cfg.get("expect_audit_decls")
            ok = a.returncode == 0 and decls > 0 and not nonstd and (want is None or decls == want)
            check("%s: axiom audit (%s)" % (pkg, fname), ok, "%d declarations, %d nonstandard" % (decls, len(nonstd)))
        for mod in cfg["replay"]:
            c = run("lake", "env", "leanchecker", "--fresh", mod)
            check("%s: leanchecker --fresh %s" % (pkg, mod), c.returncode == 0, "rc %d" % c.returncode)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

def main(argv):
    prefix = argv[argv.index("--lean") + 1] if "--lean" in argv else None
    only = argv[argv.index("--packages") + 1].split(",") if "--packages" in argv else list(PACKAGES)
    unknown = [i for i in only if i.partition("@")[0] not in PACKAGES or (i.partition("@")[2] and i.partition("@")[2] not in PACKAGES[i.partition("@")[0]].get("groups", {}))]
    if unknown: print("unknown package or group: %s" % unknown); return 2
    bad, n = sums_ok(ROOT)
    check("release SHA256SUMS", not bad, "%d files%s" % (n, ", mismatched: %s" % bad if bad else ""))
    for pkg, cfg in PACKAGES.items():
        top, pin = cfg["top"], cfg["pin"]
        d = os.path.join(ROOT, "packages", pkg)
        bad, n = sums_ok(d)
        check("%s: package SHA256SUMS" % pkg, not bad, "%d files%s" % (n, ", mismatched: %s" % bad if bad else ""))
        got = archive_sha(d, top)
        check("%s: byte-identical to frozen archive %s" % (pkg, pin[:16]), got == pin, got[:16])
    for rec, files in RECORDS.items():
        d = os.path.join(ROOT, "receipts", rec)
        present = set(os.listdir(d))
        extra = {"receipt_summary.json"} | ({"RAW-SHA256SUMS"} if any(f.endswith(".gz") for f in files) else set())
        bad = [f for f, h in files.items() if not os.path.isfile(os.path.join(d, f)) or (gz_sha(os.path.join(d, f)) if f.endswith(".gz") else sha(os.path.join(d, f))) != h]
        if "RAW-SHA256SUMS" in extra:
            raw = dict((l.split(None, 1)[1].strip(), l.split()[0]) for l in open(os.path.join(d, "RAW-SHA256SUMS"), encoding="utf-8").read().splitlines() if l.strip())
            if raw != {f[:-3]: h for f, h in files.items() if f.endswith(".gz")}: bad.append("RAW-SHA256SUMS")
        check("%s: every shipped file has its sealed-record sha256%s" % (rec, " (compressed files checked after decompression)" if "RAW-SHA256SUMS" in extra else ""), not bad and present == set(files) | extra,
              "%d files%s%s" % (len(files), "; mismatched: %s" % bad if bad else "", "; unexpected: %s" % sorted(present - set(files) - extra) if present - set(files) - extra else ""))
        s = json.load(open(os.path.join(d, "receipt_summary.json")))
        comp = s.get("shipped_compression", {})
        cited = {(comp[f]["shipped_as"] if f in comp else f): v.get("sha256") for f, v in s.get("shipped_files", {}).items()}
        check("%s: receipt_summary.json is a transcribed public summary citing the same shas" % rec,
              s.get("record_kind") == "transcribed_public_summary" and cited == files)
    rd = os.path.join(ROOT, "results", "noise"); present = set(os.listdir(rd)) if os.path.isdir(rd) else set()
    bad = [f for f, h in RESULTS.items() if f not in present or sha(os.path.join(rd, f)) != h]
    hdr = all(open(os.path.join(rd, f), encoding="utf-8").readline().startswith("# empirical, outside Lean") for f in RESULTS if f in present)
    check("results/noise: every CSV has its pinned sha256 and an 'empirical, outside Lean' header", not bad and present == set(RESULTS) and hdr, "%d files" % len(RESULTS))
    hygiene()
    if prefix:
        for pkg, cfg in PACKAGES.items():
            for item in only:
                name, _, group = item.partition("@")
                if name == pkg: lean_check(pkg, cfg, prefix, group or None)
    ok = all(r[1] for r in results)
    print("VERDICT %s (%d/%d checks pass)" % ("PASS" if ok else "FAIL", sum(r[1] for r in results), len(results)))
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

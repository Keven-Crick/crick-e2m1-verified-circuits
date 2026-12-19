#!/usr/bin/env python3
"""Included verification script: byte-level and code-level checks for this package (Python 3 standard library only).

Checks, all outside Lean:
  * weights/shor49: the 16 x 64 packed E2M1 tile equals the sparse `tile` literal in qec49/Solution.lean; block scales and the
    activation scale are unit (0x38); 580 parameter bytes = 512 + 64 + 4.
  * The 5-stage tile evaluator (re-implemented from qec49/Challenge.lean) maps every 6-bit syndrome to the majority rule.
  * Exhaustive recovery of all 508,180 Paulis of support <= 3 on the 49 sites (canonical frame: 7 X rows + the Z-row parity word).
  * Two negative controls (sign of row 0 at K=42; row 0 weight scale zeroed for K=32..47) each change 224,279 cases.
  * weights/shor49/prefixes.bin equals the recomputed ordered partial sums (biased by +2) for 64 syndromes x 5 stages x 16 rows x 64 K.
  * Generalized Shor code facts: the 42 Z checks and 6 X checks commute, k = 1, the row kernel is {0, 127}.
  * Golay: parity-check rank 11, classical minimum distance 7, perfect (unique leaders through weight 3), self-orthogonal;
    the Lean `words` literal (proofs/Golay.lean) equals the minimum-weight decoder table on all 2,048 syndromes.
  * Golay weights: the 57-tile, 4-stage network (weights/dense.e2m1, weights/block.e4m3) evaluated on all 2,048 syndromes
    equals the Lean `words` table, with every ordered partial sum in [-2, 2] and unit scales.
Usage: python3 tools/check.py   (from the package root; prints one JSON line; exit 0 iff every check passes)
"""
import functools, itertools, json, os, re, sys

def check(root):
    out = {}
    CODE = {0: 0, 2: 1, 10: -1}
    D = open(root + "/weights/shor49/dense.e2m1", "rb").read(); BL = open(root + "/weights/shor49/block.e4m3", "rb").read()
    IN = open(root + "/weights/shor49/input.e4m3", "rb").read()
    nib = lambda B, k: (B[k // 2] >> 4) if k & 1 else (B[k // 2] & 15)
    rows_b = [[(c, CODE[nib(D, r * 64 + c)]) for c in range(64) if nib(D, r * 64 + c)] for r in range(16)]
    src = open(root + "/qec49/Solution.lean").read(); i0 = src.index("def tile : Tile := [")
    lit = src[i0 + len("def tile : Tile := "): src.index("]]", i0) + 2]
    rows_l = [[(int(a), int(b)) for a, b in re.findall(r"\((\d+),(-?\d+)\)", r)] for r in re.findall(r"\[([^\[\]]*)\]", lit[1:-1])]
    out["shor_bytes_eq_lean_literal"] = rows_b == rows_l and len(D) == 512 and set(BL) == {0x38} and len(BL) == 64 and IN == b"\x38" * 4
    bit = lambda x, i: (x >> i) & 1
    def layer(v, tile):
        o = 0; ok = True
        for i, r in enumerate(tile):
            a = 0
            for c, w in r:
                a += w * bit(v, c); ok &= -2 <= a <= 2
            if a > 0: o |= 1 << i
        return o, ok
    rail = lambda x, j: x % (1 << j) + (1 << j) + ((x >> j) << (j + 1))
    def runs(tile, s):
        a = layer(rail(s, 3), tile); b = layer(rail(a[0], 2) << 7, tile); c = layer(rail(b[0], 3) << 20, tile); d = layer(c[0] << 33, tile); e = layer(d[0] << 42, tile)
        return e[0], all(x[1] for x in (a, b, c, d, e)) and a[0] < 4096 and b[0] < 4096 and c[0] < 512 and d[0] < 8192 and e[0] < 128
    count = lambda n: sum(bit(n, i) for i in range(7)); maj = lambda s: (s * 2) ^ (127 if count(s) >= 4 else 0); star = lambda x: (x >> 1) ^ ((x % 2) * 63)
    out["shor_64_majority"] = all(runs(rows_l, s) == (maj(s), True) for s in range(64))
    sites = [(r, c) for r in range(7) for c in range(7)]
    def frames(dec):
        n = bad = 0
        for w in range(4):
            for comb in itertools.combinations(sites, w):
                for ps in itertools.product((1, 2, 3), repeat=w):
                    xr = [0] * 7; zr = [0] * 7
                    for (r, c), P in zip(comb, ps):
                        if P & 1: xr[r] ^= 1 << c
                        if P & 2: zr[r] ^= 1 << c
                    ph = sum((count(zr[r]) % 2) << r for r in range(7)); n += 1
                    bad += not (all(dec[xr[r]] == xr[r] for r in range(7)) and dec[ph] == ph)
        return n, bad
    dec = {x: runs(rows_l, star(x))[0] for x in range(128)}; n, bad = frames(dec)
    out["shor_paulis_le3"] = n; out["shor_mismatches"] = bad
    t1 = [list(r) for r in rows_l]; t1[0] = [(c, -w if c == 42 else w) for c, w in t1[0]]
    t2 = [list(r) for r in rows_l]; t2[0] = [(c, w) for c, w in t2[0] if not 32 <= c <= 47]
    out["negctl_changed"] = [frames({x: runs(t, star(x))[0] for x in range(128)})[1] for t in (t1, t2)]
    # trace
    Wd = [[{0: 0, 2: 1, 10: -1}[nib(D, r * 64 + c)] for c in range(64)] for r in range(16)]; buf = bytearray()
    for s in range(64):
        v = rail(s, 3)
        for st in range(5):
            o = 0
            for r in range(16):
                a = 0
                for c in range(64):
                    a += Wd[r][c] * bit(v, c); buf.append(a + 2)
                if a > 0: o |= 1 << r
            v = [rail(o, 2) << 7, rail(o, 3) << 20, o << 33, o << 42, o][st]
    out["trace_eq_prefixes_bin"] = bytes(buf) == open(root + "/weights/shor49/prefixes.bin", "rb").read()
    # Shor code
    Z = [(1 << 7 * r) | (1 << 7 * r + c) for r in range(7) for c in range(1, 7)]; X = [sum(1 << c for c in range(7)) | sum(1 << 7 * j + c for c in range(7)) for j in range(1, 7)]
    def rank(vs):
        b = []
        for v in vs:
            for x in b: v = min(v, v ^ x)
            if v: b.append(v)
        return len(b)
    pc = lambda x: bin(x).count("1")
    out["shor_code_ok"] = all(pc(x & z) % 2 == 0 for x in X for z in Z) and 49 - rank(Z) - rank(X) == 1 and [x for x in range(128) if star(x) == 0] == [0, 127]
    # Golay code + Lean table + 57-tile network
    g = 0xae3 | (1 << 11)
    def power(i):
        v = 1
        for _ in range(i):
            v <<= 1
            if v & (1 << 11): v ^= g
        return v
    cols = [power(i) for i in range(23)]
    syn = lambda m: functools.reduce(lambda a, i: a ^ cols[i], [i for i in range(23) if m >> i & 1], 0)
    lead = {}
    for w in range(4):
        for comb in itertools.combinations(range(23), w): lead.setdefault(syn(sum(1 << i for i in comb)), []).append(sum(1 << i for i in comb))
    H = [sum(((cols[i] >> b) & 1) << i for i in range(23)) for b in range(11)]
    dmin = min(w for w in range(1, 8) for comb in itertools.combinations(range(23), w) if syn(sum(1 << i for i in comb)) == 0)
    out["golay_code_ok"] = rank(cols) == 11 and len(lead) == 2048 and all(len(v) == 1 for v in lead.values()) and dmin == 7 and all(pc(a & b) % 2 == 0 for a in H for b in H)
    gs = open(root + "/proofs/Golay.lean").read(); Wg = int(re.search(r"def words : Nat := (0x[0-9a-f]+)", gs).group(1), 16)
    lean = [(Wg >> (24 * s)) % (1 << 24) for s in range(2048)]
    out["golay_lean_words_eq_minweight"] = all(lean[s] == lead[s][0] for s in range(2048))
    GD = open(root + "/weights/dense.e2m1", "rb").read(); GS = open(root + "/weights/block.e4m3", "rb").read()
    GW = [[[CODE[(GD[(t * 16 + r) * 32 + c // 2] >> (4 if c & 1 else 0)) & 15] for c in range(64)] for r in range(16)] for t in range(57)]
    unit = len(GD) == 29184 and len(GS) == 3648 and set(GS) == {0x38} and open(root + "/weights/input.e4m3", "rb").read() == b"\x38" * 4
    def gdot(t, r, x, a=0):
        t += r // 16; row = GW[t][r % 16]; c = 0
        while x:
            if x & 1:
                a += row[c]
                if not -2 <= a <= 2: raise ValueError("range")
            x >>= 1; c += 1
        return a
    def grun(s):
        x = (s >> 5) | ((s & 31) << 6); x = (x & 31) | 32 | ((x & ~31) << 1)
        p = sum((gdot(0, i, x) > 0) << i for i in range(22)); y = 256 | (1 << 17)
        for gg in range(3): y |= (((p >> (4 * gg)) & 15) | (((p >> (12 + 4 * gg)) & 15) << 4)) << (9 * gg)
        h = sum((gdot(2, i, y) > 0) << i for i in range(64)); l = sum((gdot(6, i, y) > 0) << i for i in range(32))
        m = [gdot(8, i, l) for i in range(32)]; o = 0
        for b in range(23): o |= (gdot(56, 0, sum((gdot(10 + 2 * b, i, h, m[i]) > 0) << i for i in range(32))) > 0) << b
        return o
    try: gm = sum(grun(s) != lean[s] for s in range(2048)); grange = True
    except ValueError: gm = -1; grange = False
    out["golay_57tile_unit_scales"] = unit; out["golay_57tile_range_ok"] = grange; out["golay_57tile_mismatches_vs_lean"] = gm
    out["pass"] = (out["shor_bytes_eq_lean_literal"] and out["shor_64_majority"] and out["shor_paulis_le3"] == 508180 and out["shor_mismatches"] == 0
                   and out["negctl_changed"] == [224279, 224279] and out["trace_eq_prefixes_bin"] and out["shor_code_ok"] and out["golay_code_ok"]
                   and out["golay_lean_words_eq_minweight"] and unit and grange and gm == 0)
    return out


if __name__ == "__main__":
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    out = check(root)
    print(json.dumps(out, sort_keys=True))
    sys.exit(0 if out["pass"] else 1)

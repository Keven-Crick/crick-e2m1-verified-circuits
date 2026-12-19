# SpaceTimeNVFP4-Leapfrog: Two-Stage Strict-Ternary Space-Time Decoders, Six-Bit Side-Information Lower Bound, and [[15,1,3]] Reed–Muller Decoder (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · Lean 4.37.0, core library only (standalone 5-file layout)

This standalone pure-core Lean 4 package (`Model.lean`, `Networks.lean`, `Limit.lean`, `Proof.lean`, `Atomic.lean`; 297 lines total, `Init` only, zero external dependencies, no `lakefile.toml`) formalizes three noisy bare-ancilla rounds of the rotated `[[9,1,3]]` surface code (`1,546` single-fault events spanning `406` distinct 24-bit syndrome histories, `30` ambiguous histories, and `33` hidden Pauli classes at the all-zero history): **any recovery scheme using `< 6` bits of side information fails**, while a two-stage strict-ternary `{-1, 0, +1}` threshold network pair (`front`, 5 layers, 24-bit input, 19-bit output with ambiguity flag bit 18; `closeNet`, 4 layers, 8-bit closing key input, 18-bit recovery output; combined packed size `17,280` bytes) resolves all `1,546` single-fault events modulo the stabilizer group, with `front` alone recovering all `106` atomic (no-gate) events directly. It also verifies a 2-layer `[[15,1,3]]` CSS Reed–Muller decoder (`reedMuller`, 14-bit input, `1,728` bytes) over all `46` identity-plus-single-site Pauli errors.

## Main results (8 audited theorems, namespace `SpaceTime`)

- **Ambiguity witnesses and information-theoretic 6-bit side-information lower bound (`Limit.lean`):**
  - `SpaceTime.examples`: certifies `30` distinct ambiguous 24-bit histories, each paired with two legal single-fault events whose Pauli residuals differ outside the stabilizer group (`isBad x y = true`).
  - `SpaceTime.needSix`: proves unconditionally (without assuming linearity of the side-information map `side : Event → Nat` or decoder `dec : Nat → Nat → Nat`) that `side p < 32` (`5` bits) cannot enable exact recovery across all `1,546` events (`33` hidden classes at `h = 0` exceed `32`).
- **Two-stage strict-ternary space-time decoders and `[[15,1,3]]` Reed–Muller bonus (`Proof.lean`):**
  - `SpaceTime.layout`: certifies stabilizer check geometry (`geometry = true`), `events.length = 1546`, exact batch partition `batches.flatMap Prod.fst = events`, layer depths (`front`: 5 layers, `closeNet`: 4 layers), and packed size `size 24 front + size 8 closeNet = 17280` bytes.
  - `SpaceTime.recovery` and `SpaceTime.covered`: certify that every event in `events` appears in `batches`, that `closeNet` recovers every event modulo the 256-element stabilizer group, that bit 18 of `front` equals `ambiguous.contains h`, and that on all non-ambiguous histories `front` agrees identically with `closeNet`.
  - `SpaceTime.bonus`: certifies the 14 commuting `[[15,1,3]]` CSS Reed–Muller generators, the 2-layer `1,728`-byte `reedMuller` network, and exact recovery on all `46` inputs (`0 :: errors 15`).
- **Atomic no-gate partition and direct recovery (`Atomic.lean`):**
  - `SpaceTime.partition` and `SpaceTime.atomic`: certify that `[b0, b1, b10, b19]` partitions the `106` atomic (no-gate) events and that `front` recovers all `106` atomic events directly (masking bit 18).

All 8 theorems depend strictly on standard axioms `{propext, Classical.choice, Quot.sound}` (`needSix`, `recovery`, `covered` use all three; `examples`, `layout`, `bonus`, `partition`, `atomic` use `{propext, Classical.choice}`).

## Scope and disclosures

- **Neuron semantics — strict threshold `> 0`, NOT unbounded ReLU:** `SpaceTime.neuron` (`Model.lean`) computes a binary step threshold (`sum > 0` yields `1`, otherwise `0`), **not** unbounded linear ReLU (`max(0, sum)`). Specifically, inside `front`, pre-activation reaches `+2` (`P = 2, N = 0`, positive-minus-negative sum in `[-1, +2]`) on **2,157** neuron evaluations across the `1,546` events, and `neuron` clamps `+2` to binary `1` (`neuron [1, 1] ([0, 1], []) = (true, 1)`). By contrast, `closeNet` stays in `[-1, +1]` (`0` evaluations reaching `+2`) and `reedMuller` reaches `+2` on `0` of `46` single-site inputs. Any hardware or software deployment must implement a binary `> 0` step threshold (or clamp to `{0, 1}`), not unbounded ReLU.
- **1 KiB + 2-XOR factored lookup table is an unformalized baseline outside Lean:** The 1 KiB + 2-XOR factored lookup-table baseline (`weights/front/control.u32le`, 256 words keyed by round-2 syndrome plus 2 XOR exceptions) is an **unformalized baseline outside Lean**, checked externally across all `1,546` events rather than proved inside the Lean kernel.
- **Standalone layout (no `lakefile.toml`) and workspace isolation:** This package intentionally ships as 5 standalone Lean files with no `lakefile.toml`. Because it declares Lean namespace `SpaceTime`, build it in an isolated workspace separate from sibling packages sharing the `SpaceTime` namespace (such as `AdaptiveSurfaceFT`).
- **Fault contract and weight serialization:** The `1,546` events cover at most one bare-ancilla gate, data, or measurement fault over three noisy rounds; closing checks in `closeNet` are idealized. Bundled under `weights/` are the 4-bit E2M1 weight tiles (`dense.e2m1`), unit E4M3 (`0x38`) block scales (`block.e4m3`), tile launch descriptors (`launch.u32le`), control tables (`control.u32le`), event list (`events.u32le`), and generator metadata (`checks.json`) for `front`, `closeNet`, and `reedMuller`. Binary serialization of these files is checked externally byte-for-byte against `Networks.lean` rather than proved inside Lean. CUDA/C++ harnesses, compiled ELF binaries, shell/Python scripts, execution logs, and personal metadata files are outside Lean and excluded. No physical device noise threshold, leakage, correlated multi-fault tolerance, or latency certification is proved.
- **Verification summary:** Independently checked on both `x86_64` and `aarch64` with `Lean 4.37.0` (clean dependency-order build with zero warnings, standard-axiom audit, isolated statement-mirror `pp.all` byte identity across all 8 theorems and 37 definitions, `leanchecker --fresh` on all 5 modules, and specification-mutation testing). Two arithmetic-perturbation mutants on `Proof.lean` `def passes` (`18 → 19` and `18 → 17`) reached the 150-second per-mutant limit and are classified strictly as **inconclusive timeouts** (not counted as killed; `def passes` is pinned byte-identically by the `pp.all` statement check).

## Build and check

```sh
LEAN_PATH=. lean -o Model.olean Model.lean
LEAN_PATH=. lean -o Networks.olean Networks.lean
LEAN_PATH=. lean -o Limit.olean Limit.lean
LEAN_PATH=. lean -o Proof.olean Proof.lean
LEAN_PATH=. lean -o Atomic.olean Atomic.lean
LEAN_PATH=. leanchecker --fresh Model
LEAN_PATH=. leanchecker --fresh Networks
LEAN_PATH=. leanchecker --fresh Limit
LEAN_PATH=. leanchecker --fresh Proof
LEAN_PATH=. leanchecker --fresh Atomic
```

## Related work

- **Adaptive and compressed syndrome measurements:**
  - T. Tansuwannont, B. Pato and K. R. Brown, *Adaptive syndrome measurements for Shor-style error correction*, arXiv:2208.05601, doi:10.22331/q-2023-08-08-1075;
  - N. Delfosse and B. W. Reichardt, *Short Shor-style syndrome sequences*, arXiv:2008.05051;
  - B. Anker and M. Marvian, *Compressing Syndrome Measurement Sequences*, arXiv:2509.07288;
  - Y. Fujiwara, *Ability of stabilizer quantum error correction to protect itself from its own imperfection*, arXiv:1409.2559, doi:10.1103/PhysRevA.90.062304;
  - C.-T. Chu, *The Intrinsic Cost of Quantum Syndrome Extraction*, arXiv:2609.39705.
- **Hook-error mitigation on distance-3 codes:**
  - Y. Tomita and K. M. Svore, *Low-distance Surface Codes under Realistic Quantum Noise*, arXiv:1404.3747, doi:10.1103/PhysRevA.90.062320;
  - R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*, arXiv:1705.02329, doi:10.1103/PhysRevLett.121.050502.
- **Lean 4 formalizations of quantum error correction:**
  - J. Z. Ye and J. Palsberg, *Parametric Proof-Carrying Compilation for Quantum Error-Correction* (PC-QEC), arXiv:2611.12985;
  - S. Jain, N. Raveendran and A. Albarghouthi, *Specifying & Verifying Quantum Error-Correcting Codes* (QECLean), arXiv:2611.21236;
  - K. He, J. Chen, E. Xiong, Z. Ni, L. Zhang et al., *QECert: Formal Foundations for Quantum Error-Correction Theory in Lean*, arXiv:2611.05047;
  - M. Ehatamm, Y. Lee, X. Wu and R. Tao, *End-to-End Formalization of Quantum Error Correction* (Lean-QEC), arXiv:2605.16523;
  - F. Dehmel and S. Li, *A Symplectic Proof of the Quantum Singleton Bound*, arXiv:2602.20186.

**Search scope:** Dated arXiv search (December 18, 2026): this Lean 4 formalization of the unconditional 6-bit side-information lower bound over the 1,546 bare-ancilla space-time events, two-stage strict-ternary `> 0` threshold decoders (`front`/`closeNet`), atomic 106-event direct recovery, and 2-layer `[[15,1,3]]` Reed–Muller decoder is not stated in the audited works; priority unassessed.

## License

Apache License 2.0; see `LICENSE`.

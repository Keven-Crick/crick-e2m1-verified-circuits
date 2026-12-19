# NoisySurfaceCodeNVFP4: Lean 4 Proofs of a Six-Check Linear Syndrome Bound and Strictly Ternary E2M1 Decoders for Three-Round Single-Fault Histories

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · Lean 4.37.0, core library only

This package formalizes in Lean 4 (pure `Init`, zero external Lake dependencies) an idealized three-round single-fault syndrome-decoding problem on the canonical rotated `[[9,1,3]]` surface code and the canonical `[[7,1,3]]` Steane code, together with a verified compiler from the resulting check lookup tables to strictly ternary `E2M1` (`{−1, 0, +1}`) rightmost hard-attention and ReLU residual networks. All 288 verified test cases are **modelled fault histories, not a physical noise simulation**.

Lean proves:
1. under the canonical generators of `[[9,1,3]]` (`surface`) and `[[7,1,3]]` (`steane`), no deterministic function of the 3-round syndrome record restores every legal single-fault history into the original stabilizer span immediately after noisy round 2 (`surface_impossible`, `steane_impossible`, `obstruction`);
2. for both `[[9,1,3]]` and `[[7,1,3]]`, any fixed non-adaptive `F₂`-linear map on canonical syndromes that enables noiseless single-site Pauli recovery modulo the stabilizer span requires `r ≥ 6` output bits (`surface_minimum`, `steane_minimum`), and `r = 6` is tight (`patch_six_tight`, `steane_six_tight`);
3. revised 8-check (`patch`) and 6-check (`seven`) full stabilizer bases, as well as a compact 6-product stabilizer subset (`six`) on `[[9,1,3]]`, recover all legal 3-round single-fault histories modulo the original stabilizer groups, and their compiled strictly ternary `E2M1` networks evaluate every intermediate node within `[−2, 2]` and agree across all six modelled integer rounding formats (`E2M1`, `E4M3`, `E5M2`, `BF16`, `FP16`, `FP32`).

## Exported Networks and Wire Layout

Wire `0` is scratch; input bank register `j` is loaded onto bus wire `j + 1` on row `t` (with rounds `0, 1, 2` concatenated low-bit earliest), and the 2`n`-bit Pauli correction (`X_i` at bit `2i`, `Z_i` at bit `2i + 1`) is read on row `t + 1`.

| Network | Code & check schedule | Modelled histories | Width | Layers | Sparse B | Nonzeros | Input wires | Round-2 wires | Correction wires (`t+1`) |
|---|---|---:|---:|---:|---:|---:|---|---|---|
| `surface` | `[[9,1,3]]` rotated surface: 8 canonical checks in rounds 0–1, revised 8-check basis `patch` (support 34) in round 2 | 106 / 106 | 52 | 1,325 | 5,384 | 7,014 | 1–24 | 17–24 | 26–43 |
| `steane` | `[[7,1,3]]` Steane: 6 canonical CSS checks in rounds 0–1, revised 6-check basis `seven` (support 28) in round 2 | 82 / 82 | 41 | 805 | 3,286 | 4,274 | 1–18 | 13–18 | 20–33 |
| `surface6` | `[[9,1,3]]` rotated surface: same 6 stabilizer products `six` (support 34) in all 3 rounds | 100 / 100 | 44 | 1,027 | 4,198 | 5,476 | 1–18 | 13–18 | 20–37 |

## Main Results (24 Theorems, Namespace `NoisySurfaceCodeNVFP4`)

- **Obstruction under immediate end-of-round recovery:** `obstruction`, `surface_impossible`, `steane_impossible`, `common_correction`.
- **Six-bit `F₂`-linear lower bound and tightness:** `surface_minimum`, `steane_minimum`, `patch_six_tight`, `steane_six_tight`.
- **Stabilizer-product bases, subgroup schedule and noisy recovery:** `patch_basis`, `seven_basis`, `patch_recovers`, `seven_recovers`, `six_products`, `six_recovers`, `exists_input`.
- **Compiled ternary `E2M1` circuits, rounding invariance and packing:** `compiled_exact`, `safe_layers`, `ternary`, `packed`, `dense_wf`, `dense_roundtrip`, `compile_pack_roundtrip`, `format_bounds`, `safe_encoding`.

All 24 theorems depend only on `propext`, `Classical.choice` and `Quot.sound` (with `exists_input` using `{propext, Classical.choice}`); see `Audit.lean`.

## Scope, Exact Assumptions and Limitations

- **Phenomenological 3-round, `≤ 1` fault model (`Fault`, `legal`, `roundBits`, `history`).** All cases in this package are **modelled fault histories, not a physical noise simulation**:
  - Time consists of **3 discrete atomic rounds** (`Fin 3`: rounds `0`, `1`, `2`), starting from a known state in the canonical codespace with clean syndrome normalized to zero (negative Hermitian Pauli signs on mixed products inverted at readout).
  - Across the entire 3-round window there is **`≤ 1` phenomenological fault** in total: either zero faults (`quiet`), one single-site Pauli (`X`, `Z` or `Y`) injected before round `r` that persists unchanged through round `2` (`data r e`), or one flipped syndrome readout bit in round `r` with clean data (`flip r j`).
  - **No gate faults, no ancilla or hook-error propagation faults, no state-preparation/reset faults, and no simultaneous or multi-fault histories are modelled.** Measuring weight-6 mixed `X/Y/Z` products (`patch`, `seven`, `six`) on physical hardware requires multi-qubit extraction circuits in which a single mid-round fault can propagate into multi-qubit hook errors unless protected by flag or cat-state schedules; no circuit-level schedule or physical threshold is claimed here.
- **Obstruction boundary condition (`surface_impossible`, `steane_impossible`).** `Solves c d dec` requires zero residual data error modulo the original stabilizer span (`Span c`) **right after noisy round 2, with no ideal boundary round** and no leftover weight-1 error carried into a subsequent cycle. Relative to that immediate zero-residual requirement, a round-2 `X` error on qubit `0` triggers a single check in canonical `surface` and `steane`, producing the exact same 3-round record as a single round-2 readout flip on that check. Standard multi-round fault-tolerant error-correction definitions (extended-rectangle semantics) avoid this obstruction by allowing a round-2 fault to leave at most one correctable residual data error for the next cycle or by ending with an ideal logical readout.
- **Temporal lookup behavior (`body`, `tweakF`, `sb`).** Each network loads and delays all `3 * r` syndrome wires across the 3 rounds by one row (`delay`), and its lookup formulas (`tweakF`) inspect **only round 2** (`sb = 2 * r .. 3 * r − 1`). Under the `≤ 1`-fault promise across 3 rounds, round 2 alone acts as a single-shot data-syndrome check: every nonzero single-site Pauli has syndrome Hamming weight `≥ 2` in `patch`, `seven` and `six`, whereas a round-2 readout flip has weight `1` (defaulting `tweak` to `0`) and a round-0 or round-1 readout flip leaves round 2 equal to `0`. Two-fault events (such as a round-0 data error combined with a round-2 readout flip) lie outside `Fault`.
- **Exact quantification of `"5 cannot"` (`surface_minimum`, `steane_minimum`).** The `6 ≤ r` lower bound applies strictly to **fixed non-adaptive `F₂`-linear check maps** (`LinearRead F`: `F (i ^^^ j) = (F i ^^^ F j)`) mapping `{0..63}` into `< 2^r` from which noiseless single-site Pauli errors (`IE c`) are recoverable modulo `Span c` (`CanRead c F`). In both `surface` (24 noiseless syndromes) and `steane` (22 noiseless syndromes), pairwise XOR differences of canonical syndromes cover all 64 integers `0..63`, forcing any valid `F₂`-linear map to be injective on `{0..63}`. **It does not exclude adaptive sequential measurement schedules** (where later checks depend on earlier outcomes) or unrestricted nonlinear classical maps (`24 ≤ 32 = 2^5`).
- **Proper subgroup scope of `six` (`six_products`, `six_recovers`).** The six checks of `six` (`+IZZIZZIII`, `+ZIIIYYZYY`, `+XXIXIXIXX`, `−ZYYZZIIIZ`, `−YXIYXIXXI`, `+YIXXYIYYI`, total support 34, weights `4,6,6,6,6,6`) are fixed commuting products of canonical `surface` generators forming a **proper rank-6 subgroup** (`|Span six| = 64 < 256 = |Span surface|`). They do not stabilize `[[9,1,3]]` from an arbitrary state; assuming the state starts in the `surface` codespace, `six_recovers` (`compactOK`) proves **recovery modulo the full 8-generator `Span surface`** (preserving canonical logical `X` and `Z`). On the four surface boundary collision pairs (`Z0/Z3`, `X1/X2`, `Z5/Z8`, `X6/X7`), the lookup returns the earliest-listed representative in `IE surface`, leaving a harmless weight-2 boundary stabilizer in `Span surface \ Span six`.
- **Arithmetic, disclosures and sibling packages.** `E.ev (rnd f)` models per-node exact integer arithmetic followed by round-to-nearest-even on integers (`E2M1` clamped at `±6`; unbounded integer range on the other formats); floating-point device accumulation is not modelled. Attention is strictly causal rightmost hard-max (replace on `≥`), not softmax. Because every reachable node value is an exact integer in `[−2, 2]`, neither the half-way tie rule nor the `E2M1` saturation ceiling above `±2` is constrained by any theorem. Helper definitions `central` and `last`/`fn`/`step`/`eval` are used in internal proof modules rather than top-level theorem headers. This package is an independent Lake project alongside `VerifiedRASP`, `VerifiedCoprocessor` and `SurfaceCodeNVFP4` (sharing the strict-ternary compiler core of `SurfaceCodeNVFP4` while redefining `Code`, wire offsets and `tweak`/`body` for 3-round noisy syndrome records). No GPU or quantum processor execution is recorded here.

## Weight Files

| File | Contents |
|---|---|
| `weights/compiled.json` | Schema-1 doubled integer layers (`{−2, 0, +2}`), coefficient-free routes and packed byte arrays |
| `weights/sparse.e2m1` | Concatenated packed `E2M1` streams (`12,868` B; nibbles `{0x0, 0x2, 0xA}` encoding `0, +1, −1`) |
| `weights/dense.e2m1` + `weights/layout.json` | Row-major dense matrices padded to multiples of 32 elements (`257,360` B) |
| `weights/block.e4m3` | Uniform unit `E4M3` block scales `0x38` (`1.0`), one byte per 16 padded elements (`32,170` B) |
| `weights/tensor.f32le` | Uniform unit little-endian `FP32` per-matrix scales `1.0` (`25,256` B; `6,314` matrices) |

The Lean exporter reproduces `compiled.json`, `dense.e2m1`, `block.e4m3` and `sparse.e2m1` byte for byte:

```sh
lake env lean --run Export.lean OUT
```

## Build and Replay

```sh
lake build NoisySurfaceCodeNVFP4.Solution
lake env lean Audit.lean
lake env leanchecker --fresh NoisySurfaceCodeNVFP4.Solution
```

## Related Work and Attribution

- **Stabilizer protection against syndrome bit flips and quantum data-syndrome codes:**
  - Y. Fujiwara, *Ability of stabilizer quantum error correction to protect itself from its own imperfection*, arXiv:1409.2559, doi:10.1103/PhysRevA.90.062304 — **already establishes** the canonical CSS Steane `[[7,1,3]]` single-fault readout obstruction and an explicit 6-generator non-CSS Steane data-syndrome basis distinguishing all single data Paulis and single syndrome flips (total support 31; `seven` here is a support-28 variant);
  - A. Ashikhmin, C.-Y. Lai and T. A. Brun, *Quantum Data-Syndrome Codes*, arXiv:1907.01393, doi:10.1109/JSAC.2020.2968997;
  - K.-Y. Kuo and C.-Y. Lai, arXiv:2310.12682, doi:10.1109/TIT.2025.3529773;
  - E. Guttentag, A. Nemec and K. R. Brown, arXiv:2311.16044, doi:10.1109/ISIT57864.2024.10619479.
- **Compressed stabilizer-product schedules and single-shot soundness:**
  - B. Anker and M. Marvian, *Compressing Syndrome Measurement Sequences*, arXiv:2509.07288 — **already introduces** measuring `< n − k` stabilizer products (a proper subgroup on an already-stabilized codestate) via classical parity-check compression and combining compressed stabilizer subgroups with single-shot or data-syndrome readout;
  - E. T. Campbell, arXiv:1805.09271, doi:10.1088/2058-9565/aafc8f.
- **Circuit-level low-distance surface codes, hook errors and flag fault tolerance:**
  - Y. Tomita and K. M. Svore, arXiv:1404.3747, doi:10.1103/PhysRevA.90.062320;
  - R. Chao and B. W. Reichardt, arXiv:1705.02329, doi:10.1103/PhysRevLett.121.050502, and arXiv:1705.05365, doi:10.1038/s41534-018-0085-z;
  - C. Chamberland and M. E. Beverland, arXiv:1708.02246, doi:10.22331/q-2018-02-08-53.
- **Lean 4 and formal verification of quantum error correction:**
  - J. Z. Ye and J. Palsberg, *Parametric Proof-Carrying Compilation for Quantum Error-Correction*, arXiv:2611.12985 (Lean 4 mechanization of circuit-level distance guarantees across Standard, Flag, Shor and Knill syndrome extraction, including canonical rotated surface codes with data, readout and hook errors);
  - M. Ehatamm, Y. Lee, X. Wu and R. Tao, *End-to-End Formalization of Quantum Error Correction*, arXiv:2605.16523 (Lean 4 stabilizer-code theory and SAT-verified CSS/BB code distances);
  - K. He, J. Chen, E. Xiong et al., *QECert: Formal Foundations for Quantum Error-Correction Theory in Lean*, arXiv:2611.05047;
  - F. Dehmel and S. Li, arXiv:2602.20186 (Lean 4 symplectic Quantum Singleton Bound);
  - R. Malarchick, arXiv:2607.13062 (Lean 4 speculative window-decoding bound);
  - A. Govindankutty, arXiv:2610.03794, doi:10.1007/s42979-026-05395-6 (SMT bit-vector verification of noiseless CSS syndrome extraction).
- **Compiled transformers and learned QEC decoders:**
  - D. Lindner et al., arXiv:2301.05062; P. Shaw et al., arXiv:2410.18077; A. Yang and D. Chiang, arXiv:2404.04393; K. Crick, doi:10.5281/zenodo.25392967;
  - S. Varsamopoulos et al., doi:10.1088/2058-9565/aa955a; P. Baireuther et al., doi:10.22331/q-2018-01-29-48; C. Chamberland and P. Ronagh, doi:10.1088/2058-9565/aad1f7; J. Bausch et al., doi:10.1038/s41586-024-08148-8; S. Gicev et al., doi:10.1088/2058-9565/ae5fc9.

**Dated search note:** In dated searches of arXiv (December 18, 2026), the explicit six-product `[[9,1,3]]` rotated-surface schedule (`six`) for single-fault data-and-readout recovery and the `r ≥ 6` `F₂`-linear syndrome lower bound via 64-element difference covers (`surface_minimum`, `steane_minimum`) were not stated in arXiv:1409.2559, arXiv:1907.01393, arXiv:2509.07288, arXiv:2611.12985, arXiv:2605.16523 or arXiv:2611.05047; absence of a hit does not establish global priority, and priority is unassessed.

## License

Apache License 2.0; see `LICENSE`.

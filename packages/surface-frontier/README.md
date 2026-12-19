# SurfaceFrontier: Measurement-Count Lower Bound and 3-/4-Layer Strictly Ternary E2M1 Decoders for Rotated [[9,1,3]] (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · Lean 4.37.0, core library only

This standalone Lean 4 project (`Frontier.lean`, `Lower.lean`, `Hooks.lean`; 718 lines total, pure `Init`, zero external packages) formalizes a 6-check linear measurement lower bound on the canonical rotated `[[9,1,3]]` surface code together with six concrete 3-layer and 4-layer strictly ternary `{-1, 0, +1}` ReLU decoder networks and their packed 4-bit E2M1 weight files.

## Verified plans and decoder architectures

| Plan | Model | Checks `m` | Rank | Total weight `W` | Peak check weight `P` | Layer widths (incl. I/O) | Lean module |
|---|---|---:|---:|---:|---:|---|---|
| `six` | A (atomic) | 6 | 6 | 34 | 6 | `6 → 12 → 26 → 18` | `Frontier.lean` |
| `seven` | A (atomic) | 7 | 7 | 32 | 6 | `7 → 16 → 25 → 18` | `Frontier.lean` |
| `eight` | A (atomic) | 8 | 7 | 32 | 4 | `8 → 16 → 24 → 18` | `Frontier.lean` |
| `sixH` | H (hook tails) | 6 | 6 | 36 | 8 | `6 → 12 → 16 → 46 → 18` | `Hooks.lean` |
| `sevenH` | H (hook tails) | 7 | 7 | 32 | 6 | `7 → 14 → 24 → 54 → 18` | `Hooks.lean` |
| `eightH` | H (hook tails) | 8 | 7 | 32 | 4 | `8 → 16 → 32 → 53 → 18` | `Hooks.lean` |

## Main results (11 audited theorems, namespace `SurfaceFrontier`)

- **`Lower.lean`:**
  - `SurfaceFrontier.six_necessary`: any 8-bit `F_2`-linear map `f : Nat → Nat` with `f x < 2^m` on `0..255` that is injective on the 24 single-site error syndromes `S` of canonical `[[9,1,3]]` must satisfy `6 ≤ m`, proved via the 64-element 6-dimensional subspace `{x < 256 : x &&& 12 == 0} ⊆ S ^^^ S`.
- **`Frontier.lean` (Model A, 3-layer strict-ternary bit-sliced MLP evaluator):**
  - `checks_six`, `checks_seven`, `checks_eight`: kernel-checked (`decide +kernel`) certificates for `six` `(6,34,6)`, `seven` `(7,32,6)`, and `eight` `(8,32,4)` over all `2^m` inputs simultaneously, enforcing disjoint valid row indices, width `≤ 32`, at most 2 active `+1` and 2 active `-1` terms per neuron (`P = 2 ⇒ N ≥ 1`, so every partial sum in any summation order stays within `[-2, +2]` and every hidden activation is binary `{0, 1}`), zero output on `0` and all weight-1 readout flips, and single-site data recovery.
  - `recover`, `ignore_flip`: general extraction theorems yielding `d = 0 ∨ d ∈ basis` for every single-site Pauli `e ∈ errors` and `readOut (run p).2 (1 <<< i) = 0` for every single-bit readout flip `i < m`.
- **`Hooks.lean` (Model H, 4-layer strict-ternary decoders with bare-ancilla gate orders):**
  - `sixH_ok`, `sevenH_ok`, `eightH_ok`: kernel-checked (`decide +kernel`) certificates for `sixH` `(6,36)`, `sevenH` `(7,32)`, and `eightH` `(8,32)` (width `≤ 54`), verifying valid gate-order permutations `sixHOrder`/`sevenHOrder`/`eightHOrder`, zero output on `0` and all single final flips, and recovery modulo the full 256-element stabilizer group (`gen j`, `j < 256`) on all `27 + 4W` single-site and propagated hook-tail residuals (`171`, `155`, `155`).
  - `recovery_tail`, `covers`: general extraction theorems proving `∃ j < 256, e ^^^ readOut (run p).2 (observe p e) = gen j` for every `e ∈ allE p o`.

All 11 theorems depend only on `{propext, Classical.choice, Quot.sound}` (`checks_*` and `*H_ok` use only `{propext, Classical.choice}`); `#print axioms` commands are included at the bottom of each file.

## Scope and disclosures

- **Lean scope versus external frontier optimality.** Lean proves `m ≥ 6` (`six_necessary`) plus the 6 concrete plans and decoders (`six`/`seven`/`eight` in `Frontier.lean`; `sixH`/`sevenH`/`eightH` in `Hooks.lean`). The total-weight `W` and peak-weight `P` frontier **optimality** (`W ≥ 32` for all `m`, `m = 6 ⇒ W ≥ 34` in Model A, `m = 6 ⇒ W ≥ 36` and `P ≥ 8` in Model H) is computational, outside Lean.
- **Model H assumes an ideal final reading.** In Model H (`Hooks.lean`), a single two-qubit post-gate fault may occur during a preceding bare-ancilla extraction (whose own readout is discarded), and the decoder receives only a separate ideal-gate atomic final measurement of the same `m` products (allowing at most one final readout bit flip if no gate or data fault occurred). Model H does not tolerate hook-propagating gate faults inside the final measurement round itself.
- **Codespace entry assumed.** All 6 schedules have rank 6 or 7 (`< 8`), spanning proper subgroups of the 8-generator stabilizer group of `[[9,1,3]]`; recovery assumes the state begins in the canonical `[[9,1,3]]` codespace and corrects modulo the full 256-element stabilizer group. `peak` weights (`peak sixH = 8`, `peak sevenH = 6`, `peak eightH = 4`) are not checked inside `correctTail`.
- **Weight files and external baselines.** The 14 packed binary weight and lookup files under `weights/` (Model A: `dense.e2m1`, `block.e4m3`, `launch.u32le`, `tensor.f32le`, `six.u64le`, `seven.u64le`, `eight.u64le`, plus `signed.json`) and `weights/hooks/` (Model H: `dense.e2m1`, `block.e4m3`, `launch.u32le`, `tensor.f32le`, `sixH.u64le`, `sevenH.u64le`, `eightH.u64le`, plus `signed.json`) are byte-exact packings of the Lean `Plan` definitions verified externally across all 896 possible syndrome words and 1,914 fault histories (strictly ternary nibbles `{0, 2, 10}`, unit E4M3 block scales `0x38`, unit FP32 tensor scales `1.0`). That binary serialization is checked externally rather than proved inside Lean. GPU benchmark harnesses, continuous-noise sweeps, and the Golay `[[23,1,7]]` lookup baseline are outside Lean and excluded from this Lean leaf.

## Build and check (standalone Lean 4.37.0, no `lakefile.toml`)

```sh
LEAN_PATH=. lean -o Frontier.olean Frontier.lean
LEAN_PATH=. lean -o Lower.olean Lower.lean
LEAN_PATH=. lean -o Hooks.olean Hooks.lean
LEAN_PATH=. leanchecker --fresh Frontier
LEAN_PATH=. leanchecker --fresh Lower
LEAN_PATH=. leanchecker --fresh Hooks
```

## Related work

- **Data-syndrome protection, compressed stabilizer schedules, and adaptive measurement sequences:**
  - Y. Fujiwara, *Ability of stabilizer quantum error correction to protect itself from its own imperfection*, arXiv:1409.2559, doi:10.1103/PhysRevA.90.062304;
  - B. Anker and M. Marvian, *Compressing Syndrome Measurement Sequences*, arXiv:2509.07288;
  - N. Delfosse and B. W. Reichardt, *Short Shor-style syndrome sequences*, arXiv:2008.05051;
  - T. Tansuwannont, B. Pato and K. R. Brown, *Adaptive syndrome measurements for Shor-style error correction*, arXiv:2208.05601, doi:10.22331/q-2023-08-08-1075;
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

**Search scope:** Dated arXiv search (December 18, 2026): the Lean 4 formalization of the six-check `F_2`-linear lower bound and 3-/4-layer strictly ternary E2M1 bit-sliced decoders for atomic and bare-ancilla hook-tail recovery on rotated `[[9,1,3]]` is not stated in the audited works; priority unassessed.

## License

Apache License 2.0; see `LICENSE`.

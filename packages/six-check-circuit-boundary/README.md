# Six-Check Circuit Boundary: Fixed-Linear vs. Adaptive Closing Readout on Rotated [[9,1,3]] (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · Lean 4.37.0, core library only

This package formalizes in Lean 4 (pure `Init`, zero external packages) a closing-readout separation on the 61 ambiguous 18-bit noisy records produced by three sequential bare-ancilla rounds of a six-product stabilizer schedule on the rotated distance-3 surface code `[[9,1,3]]`. On the supplied ambiguity groups, **7 fixed linear closing checks are necessary and sufficient**, whereas **6 adaptive closing checks are necessary and sufficient**.

## Main results (5 theorems, namespace `Boundary`, `proof/Boundary.lean`)

- `Boundary.computed`: verifies that the 256-bit integer `mask` equals `bits forbidden`, the union of all nonzero 8-bit XOR syndrome differences `(a % 256) ^^^ (b % 256)` between distinct 10-bit Pauli error classes within each of the 61 groups in `groups`.
- `Boundary.lower`: for any function `f : Nat → Nat` and `r : Nat` satisfying `Linear f` (`∀ i j, f (i ^^^ j) = f i ^^^ f j`), `∀ i < 256, f i < 2^r`, and `Valid f` (separates every distinct pair within every group using only `a % 256`), proves `7 ≤ r` via the 128-element 7-dimensional subspace `H = {x < 256 : ¬x.testBit 3}` whose 127 nonzero elements all lie in `forbidden`.
- `Boundary.upper`: exhibits `compress x := x % 2^7 ^^^ (if x.testBit 7 then 72 else 0)` (kernel `{0, 200}` on `0..255`), proving `Linear compress ∧ (∀ i, compress i < 128) ∧ Valid compress`.
- `Boundary.adaptiveLower`: for any function `f : Nat → Nat` (without linearity) mapping the 41 distinct classes of the all-zero noisy record `groups.headD []` injectively into `{0, …, 2^r - 1}`, proves `6 ≤ r`.
- `Boundary.adaptiveUpper`: proves `∃ ts : List Query, works ts`, witnessed by 61 explicit binary decision trees `forest` of depth at most 6 over 10 allowed queries (`answer j x` for `j < 10`: the 8 canonical stabilizer bits `0..7` plus parities `bit 2 ^^ bit 3` and `bit 6 ^^ bit 7`, depending strictly on `x % 256`).

All 5 theorems depend only on `{propext, Classical.choice, Quot.sound}` (`computed` and `adaptiveUpper` use only `{propext, Classical.choice}`); see `proof/Audit.lean`.

## Scope and disclosures

- **Lean boundary.** Lean starts from the hardcoded `groups` (the circuit-to-list translation, Stim replay, and the readout-wait crossover are outside Lean). The accompanying JSON files (`circuits.json`, `boundary.json`, `adaptive.json`) record the three-round bare-ancilla single-fault specification (1,630 paths across 374 observed 18-bit histories, 61 ambiguous groups, 41 classes on the all-zero history), the physical 7-check linear decoder, and the 61 adaptive decision trees.
- **Quantification of `lower`.** `lower` rules out fixed history-independent linear maps only. The stronger per-history obstruction for the all-zero noisy record alone (203 forbidden differences and 52 allowed nonzero vectors containing no allowed independent pair) is verified externally on the data, not in Lean.
- **Idealized closing checks and external weight checks.** The closing checks are idealized (noiseless atomic measurements with zero gate faults, readout flips, or feedback-latency errors). The physical check weight `≤ 4` (the 8 canonical rotated-surface stabilizers of weights `[4,4,2,2,4,4,2,2]` plus the two weight-4 products `ZIIZIZIIZ` and `IXXIIIXXI`), the worst-case root-to-leaf summed support `≤ 24` across all 1,630 paths, and the physical 7-check realization of total support 26 (`masks = [4, 1, 2, 16, 32, 72, 136]`, sharing kernel `{0, 200}` with `compress`) are desk-checked on the bundled JSON data, not proved in Lean.
- **No device or latency certification.** No theorem here certifies physical hardware, continuous noise rates, or wall-clock feedback latency.

## Data files

| File | Contents |
|---|---|
| `circuits.json` | Canonical rotated `[[9,1,3]]` (`local8`) and six-product (`compact6`) rows, gate orders, path counts (1,186 / 1,630), and ambiguity counts |
| `boundary.json` | Physical 7-check linear closing readout (`masks = [4,1,2,16,32,72,136]`, total weight 26, kernel `{0, 200}`) and 578-entry recovery table |
| `adaptive.json` | Allowed 10 checks (max weight 4), history-indexed decision trees (depth `≤ 6`, summed support `≤ 24`), and Pauli correction representatives |

## Build and check

```sh
cd proof
lake build
lake env lean Audit.lean
lake env leanchecker --fresh Boundary
```

## Related work

- **Adaptive syndrome measurement and short measurement sequences:**
  - T. Tansuwannont, B. Pato and K. R. Brown, *Adaptive syndrome measurements for Shor-style error correction*, arXiv:2208.05601, doi:10.22331/q-2023-08-08-1075;
  - N. Delfosse and B. W. Reichardt, *Short Shor-style syndrome sequences*, arXiv:2008.05051;
  - B. Anker and M. Marvian, *Compressing Syndrome Measurement Sequences*, arXiv:2509.07288;
  - Y. Fujiwara, *Ability of stabilizer quantum error correction to protect itself from its own imperfection*, arXiv:1409.2559, doi:10.1103/PhysRevA.90.062304;
  - C.-T. Chu, *The Intrinsic Cost of Quantum Syndrome Extraction*, arXiv:2609.39705.
- **Circuit-level hook-error mitigation on distance-3 codes:**
  - Y. Tomita and K. M. Svore, *Low-distance Surface Codes under Realistic Quantum Noise*, arXiv:1404.3747, doi:10.1103/PhysRevA.90.062320;
  - R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*, arXiv:1705.02329, doi:10.1103/PhysRevLett.121.050502.
- **Lean 4 formalizations of quantum error correction:**
  - J. Z. Ye and J. Palsberg, *Parametric Proof-Carrying Compilation for Quantum Error-Correction* (PC-QEC), arXiv:2611.12985;
  - S. Jain, N. Raveendran and A. Albarghouthi, *Specifying & Verifying Quantum Error-Correcting Codes* (QECLean), arXiv:2611.21236;
  - K. He, J. Chen, E. Xiong, Z. Ni, L. Zhang et al., *QECert: Formal Foundations for Quantum Error-Correction Theory in Lean*, arXiv:2611.05047;
  - M. Ehatamm, Y. Lee, X. Wu and R. Tao, *End-to-End Formalization of Quantum Error Correction* (Lean-QEC), arXiv:2605.16523;
  - F. Dehmel and S. Li, *A Symplectic Proof of the Quantum Singleton Bound*, arXiv:2602.20186.

**Search scope:** Dated arXiv search (December 18, 2026): the Lean 4 formalization of the seven-check fixed-linear versus six-check adaptive closing-readout separation on the 61 ambiguity groups of the three-round rotated `[[9,1,3]]` six-product circuit is not stated in the audited works; priority unassessed.

## License

Apache License 2.0; see `LICENSE`.

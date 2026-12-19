# SpaceTimeNVFP4 (`AdaptiveSurfaceFT`): Noisy Closing-Readout Bounds and 4-Layer Ternary Decoders on Rotated [[9,1,3]] plus [[15,1,3]] Reed–Muller (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · Lean 4.37.0, core library only

This Lake package (`AdaptiveSurfaceFT`, single proof module `AdaptiveSurfaceFT/Solution.lean`, 324 lines, pure `Init`, zero external packages) formalizes in Lean 4 the closing-measurement bounds for three noisy bare-ancilla rounds of the six-product rotated `[[9,1,3]]` surface-code schedule when closing queries are restricted to weight-`≤ 4` stabilizer products and the single total fault may instead be a closing readout flip: **7 adaptive checks and 8 fixed checks are necessary and sufficient** (rising from 6 adaptive / 7 fixed under ideal closing readout). It also verifies two 4-layer strict-ternary `{-1, 0, +1}` ReLU networks (`ideal`: `6 → 12 → 16 → 61 → 18`; `noisy`: `7 → 14 → 23 → 61 → 18`) and a 2-layer `[[15,1,3]]` CSS Reed–Muller decoder (`rm15`: `8 → 16 → 30`).

## Main results (19 audited theorems, namespaces `SpaceTime` and `SpaceTime.RM`)

- **Allowed query set, schedules, and 4-layer strict-ternary networks:**
  - `SpaceTime.hardware`: certifies that `allowed` equals all 26 nonidentity stabilizer products of weight `≤ 4` and that `idealQ`, `noisyQ`, and `fixed` (8 checks) use only allowed queries.
  - `SpaceTime.idealNetwork`, `SpaceTime.noisyNetwork`: kernel-checked (`decide +kernel`) bit-sliced evaluation of the 4-layer strict-ternary networks `ideal` and `noisy` over all 64 / 128 effective closing words (`c == 0 && z == 0 && b &&& x == b`, so every partial sum in any summation order stays within `[-2, +2]` and every hidden activation is binary `{0, 1}`).
  - `SpaceTime.schedule`, `SpaceTime.closingReadout`, `SpaceTime.allFaults`, `SpaceTime.decoder_exact`, `SpaceTime.compiled`: certify the 6-check bare-ancilla gate order, 539 reduced single-fault cases (covering all 1,630 three-round single-fault paths), single closing readout flip rejection on the quiet path, and stabilizer-group recovery by both the adaptive networks and the 8-check fixed table.
- **Tight lower bounds under a closing readout flip (`SpaceTime`):**
  - `SpaceTime.witnesses`, `SpaceTime.fiveImpossible`, `SpaceTime.exclusive`: certify 19 explicit last-round zero-history silent hook witnesses, prove via kernel-checked recursive branch-and-bound (`blocked 5 524287 = true`) that no 5 weight-`≤ 4` queries cover them, and show each weight-`≤ 4` query hits at most one of 4 exclusive witnesses.
  - `SpaceTime.fixedNecessary` (`8 ≤ qs.length`) and `SpaceTime.adaptiveNecessary` (`7 ≤ qs.length + 1`): establish the tight lower bounds over arbitrary lists/multisets of weight-`≤ 4` queries; `SpaceTime.noHistoryOnly` records the concrete silent hook witness `(5, 4, 1)` (`syndrome = 39`).
- **Two-layer `[[15,1,3]]` CSS Reed–Muller decoder (`SpaceTime.RM`):**
  - `SpaceTime.RM.selfOrthogonal`, `SpaceTime.RM.generatorRank`, `SpaceTime.RM.distanceWitness`, `SpaceTime.RM.network`, `SpaceTime.RM.correctsBoth`: verify CSS commutativity, generator independence (4 X checks, 10 Z checks), a weight-3 logical witness, the 2-layer strict-ternary truth table (`8 → 16 → 30`), and exact single-site recovery across all `16 × 16` X/Z linear syndromes.

All 19 theorems depend only on `{propext, Classical.choice, Quot.sound}` (`decoder_exact`, `fixedNecessary`, `adaptiveNecessary`, `compiled` use all three; the other 15 use `{propext, Classical.choice}`); see `Audit.lean`.

## Scope and disclosures

- **Independent verification record (upstream sandbox disabled):** The upstream comparator run executed with sandboxing disabled and is **not trusted**; independent dual-ISA `Lean 4.37.0` verification (`lake build`, `pp.all` statement identity, zero custom axioms, and `leanchecker --fresh`) is the sole trusted verification of record.
- **Optional `next0..6` banks are outside Lean:** The seven optional 3-layer next-query selection banks (`next0..6`) are outside the Lean theorem and excluded from this Lean leaf.
- **Fault contract:** Closing gates are idealized; the single total fault excludes a closing readout flip combined with an earlier fault; closing queries are restricted to the 26 nonidentity weight-`≤ 4` stabilizer products. No physical device noise threshold, leakage, correlated multi-fault tolerance, or feedback latency is proved.
- **Weight files and excluded external artifacts:** Bundled under `weights/` are the verified 4-bit E2M1 weight and unit E4M3 (`0x38`) block-scale files plus lookup/case/control tables for `ideal` (warp-lane 16×64 tiles, 4,096 B weights, 64 LUT words, 1,630 cases), `noisy` (warp-lane 16×64 tiles, 4,608 B weights, 128 LUT words, 1,637 cases), and `rm15` (row-major 2-layer, 736 B weights, 256 words). Binary serialization of these files is checked externally byte-for-byte against the Lean `Plan` definitions rather than proved inside Lean. CUDA/ELF binaries, Stim propagation scripts, continuous-noise parallel-timing grids, and metadata files with personal contact details are outside Lean and excluded.
- **Workspace isolation:** This package declares Lake package name `AdaptiveSurfaceFT` and Lean namespace `SpaceTime`; build it in an isolated workspace separate from sibling packages sharing either name.

## Build and check

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh AdaptiveSurfaceFT.Solution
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

**Search scope:** Dated arXiv search (December 18, 2026): this Lean 4 formalization of the noisy closing-readout 7-adaptive / 8-fixed bounds over weight-`≤ 4` stabilizer queries, 4-layer strict-ternary E2M1 decoders, and 2-layer `[[15,1,3]]` Reed–Muller decoder is not stated in the audited works; priority unassessed.

## License

Apache License 2.0; see `LICENSE`.

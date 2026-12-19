# AdaptiveSurfaceFT: Lean 4 Proofs of Three-Round Bare-Ancilla Circuit Cataloguing, Noisy Closing-Readout Bounds, and Closing-Gate Fault Containment on Rotated [[9,1,3]]

Keven Crick · Independent Researcher · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · Lean 4.37.0, core library only

This package formalizes in pure-core Lean 4 (`Init` only, zero external Lake dependencies, 11 theorems in `AdaptiveSurfaceFT/Solution.lean`) the three-round bare-ancilla `compact6` fault-propagation catalogue on the rotated `[[9,1,3]]` surface code together with tight closing-measurement lower and upper bounds under noisy closing readouts and closing controlled-gate faults, restricted to weight-at-most-4 stabilizer-product measurements (`masks`, 26 checks). All verified trajectories are **modelled fault histories, not a physical noise simulation**.

## Three-Tier Closing-Measurement Staircase Across Companion Packages

After three sequential bare-ancilla rounds of the six-product rotated `[[9,1,3]]` stabilizer schedule `six = [2600, 257794, 83013, 131774, 20935, 62291]` (total gate support 34 per round = 102 controlled interactions and 18 ancilla readouts across 3 rounds, producing 1,630 single-fault or quiet circuit trajectories across 374 reachable 18-bit syndrome histories and 61 ambiguous histories), closing measurements drawn from weight-at-most-4 stabilizer products obey a three-tier separation spanning two companion packages:

| Tier | Closing fault model (at most 1 fault total across 3 rounds + closing) | Fixed weight-`<= 4` list | Adaptive weight-`<= 4` binary decision tree | Formalized in |
|---|---|---|---|---|
| **Baseline (ideal closure)** | Prior 3-round circuit fault; ideal noise-free closing measurements | `7` checks necessary & sufficient (`F2`-linear) | `6` checks necessary & sufficient | Companion package `six-check-circuit-boundary` (`Boundary.lean`, 5 theorems; **not** re-proved here) |
| **Noisy closing readout** | Prior 3-round circuit fault **or** 1 closing readout bit flip; exact weight-`0` restoration mod `Span(local8)` | `8` checks and total support `32` necessary & sufficient (`fixed_lower`, `fixed_upper`; 1,638 paths) | Worst-case depth `7` and clean-path length `6` necessary & sufficient (`missed`, `adaptive_lower`, `adaptive_upper`; 374 trees `forest`, mass `<= 28`, 1,636 paths) | **`AdaptiveSurfaceFT`** (`Solution.lean`) |
| **Closing controlled-gate fault containment** | Same exact restoration on prior faults & closing readout flips, **plus** weight-`<= 1` residual containment (`small`) of 1 closing controlled-gate fault on `h = 0` | Open (not settled in this study) | Depth `<= 7` impossible under **any** valid closing gate ordering (`attack`, `gate_lower`); depth `8`, clean-path length `6`, and mass `32` sufficient on `h = 0` (`gate_upper`: `guarded`, `guardOrder`) | **`AdaptiveSurfaceFT`** (`Solution.lean`) |

## Main Results (11 Theorems, Namespace `AdaptiveSurfaceFT`)

- **In-Lean 1,630-path bare-ancilla circuit catalogue and allowed weight-`<= 4` checks:**
  - `catalog_exact`: `pathWords.length = 1630`, `histories.length = 374`, `groups.length = 374`, `histories.head? = some 0`, `(groups.headD []).length = 41`, and radix-deduplicated `pathWords` equals `catalog` (578 unique `(history, class)` pairs).
  - `path_iff`: membership equivalence `v ∈ pathWords ↔ v ∈ catalog` for every `v : Nat`.
  - `masks_exact`: filtering `0..255` for nonzero `Span(local8)` combinations of physical Pauli weight `<= 4` yields the exact 26-element list `masks`.
- **Noisy closing-readout lower and upper bounds:**
  - `fixed_lower` and `fixed_upper`: any fixed check list `ms` satisfying `FixedOK ms` satisfies `8 ≤ ms.length ∧ 32 ≤ load ms` (already forced on `h = 0`, even permitting repeated checks), matched by `ms = [1, 2, 20, 32, 73, 80, 134, 168]` (`length = 8`, `load = 32`).
  - `missed`, `adaptive_lower`, and `adaptive_upper`: every list of at most 5 checks in `masks` misses at least one nonzero `silent` class on `h = 0`; consequently every `TreeOK` decision tree on `h = 0` satisfies `7 ≤ depth t ∧ 6 ≤ (cleanPath t).length`, matched across all 374 histories by `forest` (`Works forest`: `depth ≤ 7`, `mass ≤ 28`, clean-path length `6`).
- **Closing controlled-gate fault impossibility at depth 7 and sufficiency at depth 8 (`h = 0`):**
  - `attack` and `gate_lower`: on the 20-class subset `core ⊂ silent`, any `TreeOK` tree satisfying `necessary t = true` (which holds for every tree satisfying `physical t os = true` under any valid per-step gate ordering `os`) requires `8 ≤ depth t`.
  - `gate_upper`: `(guarded, guardOrder)` satisfies `Robust guarded guardOrder`, `depth guarded = 8`, `(cleanPath guarded).length = 6`, and `mass guarded ≤ 32` (achieving `mass guarded = 32` with equality), containing all `6 × 4 × 15 = 360` closing controlled-gate faults on `h = 0` to residual weight at most `1` modulo `Span(local8)`.

All 11 theorems depend only on the standard Lean axioms `{propext, Classical.choice, Quot.sound}`; see `Audit.lean`.

## Portable Three-Layer `E2M1` Next-Check Selector Buffers (`weights/`, `guarded_weights/`)

Alongside the Lean proofs and JSON controller tables (`controller.json`, `guarded_controller.json`, `circuits.json`, `groups.json`, `guarded.json`), `weights/` (39,828 B) and `guarded_weights/` (67,620 B) hold portable 3-layer strictly ternary `E2M1` (`{−1, 0, +1}`, nibble codes `{0xA, 0x0, 0x2}`, packed two nibbles per byte with low nibble in bits `0..3`, row stride padded to multiples of 64) and unit `0x38` `UE4M3` block-scale matrices (`1.0`, one byte per 16 padded elements, plus unit `[1.0f, 1.0f, 1.0f]` `tensor.f32le`) for the two stateless next-check selectors:

| Selector directory | Line identifier | Input width (+ bias col) | Layer shapes (`X`, `Y`, `Z`) | Active decision nodes | Direct verification suite (`456` vectors) | Factorized address space |
|---|---|---|---|---:|---:|---:|
| `weights/` | `adaptive.selector` | `320` (`+1` at `320`) | `109×321`, `210×110`, `8×210` (`35,392` B `dense.e2m1` + `4,424` B `block.e4m3`) | `210` | `212` (`210` nodes + sentinels `(0,0)`, `(262143,127)`) | `2^18 × 128 = 33,554,432` |
| `guarded_weights/` | `guarded.selector` | `448` (`+1` at `448`) | `140×449`, `242×141`, `8×242` (`60,096` B `dense.e2m1` + `7,512` B `block.e4m3`) | `242` | `244` (`242` nodes + sentinels `(0,0)`, `(262143,127)`) | `2^18 × 256 = 67,108,864` |

Each query `(h, a)` (`0 ≤ h < 2^18`, binary-heap prefix `a` starting at `1`, `a -> 2a + b` on measurement outcome `b ∈ {0, 1}`, and `a = 0` at maximum depth) sets four one-hot indicators at columns `h & 63`, `64 + ((h >> 6) & 63)`, `128 + (h >> 12)`, and `192 + a` plus the bias column (`320` or `448`), passes through two ReLU threshold-`2` AND layers (all pre-activations in `[−1, 2]`), and emits the 8-bit next-check mask `m ∈ 0..255` (`0` = stop). Under integer `(h << 8) | a` input packing, the **456 selector decision-node and sentinel vectors** (`212 + 244`) evaluate every active internal tree node plus two zero-output sentinels per selector, while closed-loop trajectory replay exercises `1,636` standard paths (`3,958` selector calls) and `1,996` guarded paths (`6,836` selector calls).

## Scope, Exact Assumptions and Outside-Lean Disclosures

1. **Modelled fault histories, not a physical noise simulation (`≤ 1` total fault across `3 rounds + closing`).** Time in Lean consists of 3 sequential bare-ancilla `compact6` rounds (`events`, `pathWords`: 27 pre-round single-qubit data Paulis, 6 readout bit flips, and `34 × 15 = 510` post-interaction two-qubit ancilla-data Paulis per round, plus the quiet path `0`) followed by closing stabilizer-product checks. Across the entire `(3 rounds + closing)` window, at most **one** fault occurs; simultaneous prior circuit faults and closing faults lie outside the Lean theorems. Codespace entry before round 0 is assumed.
2. **Baseline ideal-closure tier lives in `six-check-circuit-boundary` (Guard a).** The ideal-closure `7`-fixed-linear vs `6`-adaptive separation on the 61 ambiguous histories is proved in the companion package `six-check-circuit-boundary` (`Boundary.lean`) and is referenced here strictly as context, not re-proved in `AdaptiveSurfaceFT`.
3. **Zero-history (`h = 0`) scope of `gate_upper` and 374-history controller splicing (Guard b).** `gate_upper` proves `Robust guarded guardOrder` on the zero-history (`h = 0`) tree (`silent`: 40 nonzero classes + `0`, 6 clean-path readout flips, and 360 clean-spine closing-gate faults). Because any nonzero 18-bit history `h ≠ 0` (`histories[1..373]`) has already consumed the single fault during rounds 0–2 under the `≤ 1`-fault promise, zero faults occur during its closing checks, and `guarded_controller.json` reuses `forest[1..373]` from `adaptive_upper` (`Works forest`). Splicing `guarded` at `h = 0` with `forest[1..373]` across all `1,996` combined trajectories and mapping 10-bit coset IDs (`cls`) to physical 9-qubit Pauli corrections (`corrections`) are verified outside Lean.
4. **Portable `dense.e2m1` / `block.e4m3` / `tensor.f32le` selector weights are compiled and checked outside Lean.** Unlike packages that formalize `E2M1` network compilation inside Lean, `weights/` and `guarded_weights/` are exported outside Lean from `controller.json` and `guarded_controller.json` and output **only** the 8-bit next-check mask (relying on external tables for final Pauli corrections, custom clean-path site orders `guardOrder`, Hermitian sign calibration, and off-catalogue fallback). Lean certifies the mathematical fault catalogue and decision-tree bounds only; it does not model any GPU microarchitecture, PTX/SASS instruction, or floating-point accumulation behavior.
5. **Unsigned symplectic representation and external Clifford/Stim checks.** Lean represents 9-qubit Paulis as unsigned 18-bit integers (`parity`, `comm`) and defines `cls` directly as the 10-bit commutation word against `local8` plus logical `X = 4161` and `Z = 42` without proving `ker(cls) = Span(local8)` inside Lean; `-1` Hermitian stabilizer signs on mixed `X/Y/Z` products and external Clifford/Stim circuit replay are checked outside Lean.
6. **Closing check weight cap (`wt m ≤ 4`), open fixed-schedule gate bound, and internal structure.** All lower bounds (`fixed_lower`, `adaptive_lower`, `gate_lower`) quantify over `masks` (weight-`<= 4` products in `Span(local8)`); weight-5 and weight-6 closing checks are excluded by definition. Why weight-`<= 1` containment (`small`) is used for closing gate faults: a data Pauli after the final two-qubit gate of the final clean-path check flips zero syndrome bits and is indistinguishable from `0` (standard 1-fault extended-rectangle containment). Whether a fixed weight-`<= 4` closing list achieves closing-gate fault containment is open. In `Solution.lean`, `singles` is queried only via order-invariant membership in `small`, `mass guarded = 32` holds with exact equality in `gate_upper`, and definitions `Protected` and `tail` appear in internal lemmas (`peel`, `last_two`) rather than top-level theorem headers.
7. **External multi-fault stochastic timing/feedback study disclosure (no speed or threshold advantage claimed).** In external multi-fault Monte Carlo sweeps across 468 noise/timing parameter points (outside this archive), serial 3-round `compact6` extraction (`102 t_g + 18 t_m`) vs parallel 3-round `local8` extraction (`12 t_g + 3 t_m`) achieves **`0 / 468` mean-elapsed-time wins** and **`0 / 468` ideal-final-syndrome logical-error wins** over `parallel8` (reducing exact zero-weight frame residual rates only in `19 / 468` adaptive and `24 / 468` guarded low-noise, short-feedback grid points). No runtime or threshold advantage over parallel local syndrome extraction is claimed.

## Build and Replay

```sh
LEAN_NUM_THREADS=1 lake build AdaptiveSurfaceFT.Solution
LEAN_NUM_THREADS=1 lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh AdaptiveSurfaceFT.Solution
```

## Related Work and Attribution

- **Noisy syndrome extraction and quantum data-syndrome codes:**
  - Y. Fujiwara, *Ability of stabilizer quantum error correction to protect itself from its own imperfection*, arXiv:1409.2559, doi:10.1103/PhysRevA.90.062304;
  - A. Ashikhmin, C.-Y. Lai and T. A. Brun, *Quantum Data-Syndrome Codes*, arXiv:1907.01393, doi:10.1109/JSAC.2020.2968997.
- **Short and adaptive Shor-style syndrome sequences:**
  - N. Delfosse and B. W. Reichardt, *Short Shor-style syndrome sequences*, arXiv:2008.05051;
  - T. Tansuwannont, B. Pato and K. R. Brown, *Adaptive syndrome measurements for Shor-style error correction*, arXiv:2208.05601, doi:10.22331/q-2023-08-08-1075;
  - Z. Wang and T. A. Brun, *Adaptive Loss-tolerant Syndrome Measurements*, arXiv:2603.17988.
- **Compressed stabilizer-product schedules, single-shot soundness, and circuit gate bounds:**
  - B. Anker and M. Marvian, *Compressing Syndrome Measurement Sequences*, arXiv:2509.07288;
  - E. T. Campbell, *A theory of single-shot error correction for adversarial noise*, arXiv:1805.09271, doi:10.1088/2058-9565/aafc8f;
  - C.-T. Chu, *The Intrinsic Cost of Quantum Syndrome Extraction*, arXiv:2609.39705.
- **Flag fault-tolerant extraction and low-distance surface-code hook ordering:**
  - Y. Tomita and K. M. Svore, *Low-distance Surface Codes under Realistic Quantum Noise*, arXiv:1404.3747, doi:10.1103/PhysRevA.90.062320;
  - R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*, arXiv:1705.02329, doi:10.1103/PhysRevLett.121.050502;
  - C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction with arbitrary distance codes*, arXiv:1708.02246, doi:10.22331/q-2018-02-08-53;
  - T. Tansuwannont, C. Chamberland and D. Leung, *Flag fault-tolerant error correction, measurement, and quantum computation for cyclic CSS codes*, arXiv:1803.09758, doi:10.1103/PhysRevA.101.012342.
- **Lean 4 formalizations of quantum error correction and compiled `E2M1` circuits:**
  - J. Z. Ye and J. Palsberg, *Parametric Proof-Carrying Compilation for Quantum Error-Correction*, arXiv:2611.12985;
  - S. Jain, N. Raveendran and A. Albarghouthi, *Specifying & Verifying Quantum Error-Correcting Codes*, arXiv:2611.21236;
  - K. He, J. Chen, E. Xiong et al., *QECert: Formal Foundations for Quantum Error-Correction Theory in Lean*, arXiv:2611.05047;
  - M. Ehatamm, Y. Lee, X. Wu and R. Tao, *End-to-End Formalization of Quantum Error Correction*, arXiv:2605.16523;
  - F. Dehmel and S. Li, *A Symplectic Proof of the Quantum Singleton Bound*, arXiv:2602.20186;
  - R. Malarchick, arXiv:2607.13062;
  - K. Crick, *Certified Weight-Space Programming in Hardware-Native E2M1 (NVFP4)*, doi:10.5281/zenodo.25392967.

**Dated search note:** In dated searches of arXiv (December 18, 2026), a Lean 4 mechanization of the 1,630-path three-round bare-ancilla `compact6` rotated-`[[9,1,3]]` circuit catalogue together with the weight-`<= 4` noisy closing-readout bounds (`8` fixed vs `7` adaptive) and closing controlled-gate fault containment bounds (`7` adaptive impossible vs `8` adaptive sufficient) was not stated in arXiv:1409.2559, arXiv:2008.05051, arXiv:2208.05601, arXiv:1705.02329, arXiv:2509.07288, arXiv:2611.12985, arXiv:2611.21236, arXiv:2611.05047 or arXiv:2605.16523; absence of a hit does not establish global priority, and priority is unassessed.

## License

Apache License 2.0; see `LICENSE`.

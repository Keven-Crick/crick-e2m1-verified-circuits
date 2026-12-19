# VerifiedCoprocessor: exact E2M1 circuits for bounded-depth Dyck-2 and Steane-code syndrome decoding (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · version 1.0.0 · Lean 4.37.0, core library only

This package compiles a Boolean sequence language (CoreRASP: constant, NOT, AND, XOR, NOR and a strictly causal "value at the most recent marked earlier row" operation) into fixed transformer-style networks with residual wires, ReLU feed-forward units and one rightmost hard-attention head per lookup. Every coefficient is −1, 0, 1 or 2 and is stored as a 4-bit E2M1 code. Lean proves, for every program and every input stream, that every intermediate value of the network lies in [−2, 2] and that the network computes the source program exactly under any rounding that leaves the integers −2..2 unchanged; this covers E2M1, E4M3, E5M2, BF16, FP16 and FP32 round-to-nearest-even on the reachable values. There is no training: the weights are produced by the compiler.

## Main results (34 theorems, namespace `VerifiedCoprocessor`)

| Module | Theorems |
|---|---|
| Compiler | `compile_wf` (codes in {−2,0,2,4}, i.e. values −1..2), `compile_safe`, `every_layer_safe`, `compile_sound`, `stable`, `fixed_run` |
| Precision | `code_ok`, `pair_ok`, `compile_pack_roundtrip`, `format_bounds`, `fixes_two`, `safe_encoding`, `layer_rounding`, `compile_rounding_invariant`, `packed_boot`, `packed_sound` |
| Brackets | `dyck_correct`, `dyck_exact`, `aperiodic` |
| Syndrome | `arith_ok`, `syndrome_verifier` |
| Steane | `steane_exact`, `measured_exact` |
| Pauli | `row_syndrome`, `one_error`, `action_inverse`, `commutation`, `syndrome_sign`, `codewords` |
| Solution | `frame_recovery`, `transmit`, `repair_word`, `direct_recovery`, `steane_logical` |

All 34 depend only on `propext`, `Classical.choice` and `Quot.sound` (`stable` on none); see `Audit.lean`.

## Compiled networks

| Network | Width | Layers | Nonzero coefficients | Packed bytes |
|---|---:|---:|---:|---:|
| Depth-≤2 Dyck-2 recognizer | 28 | 35 | 173 | 141 |
| Steane frame decoder (syndrome, correction, residual) | 71 | 104 | 580 | 466 |
| Steane measured-syndrome decoder | 57 | 80 | 388 | 322 |
| Parity clause, lags 0, 2, 4, 6 | 5 | 54 | 220 | 210 |

## Scope and exact meaning

- **Dyck-2.** The recognizer accepts exactly the words over two bracket types whose nesting depth never exceeds 2 (depth-≤2 Dyck-2), exact at every length: for every token stream and every prefix length L, the output at row L is 1 iff the prefix is such a word (`dyck_correct`, `dyck_exact`). Words of depth 3, such as `((()))`, are rejected. It is a structural check on four tokens only. `aperiodic` proves F⁴ = F³ for the stack transformer of every word.
- **Steane [[7,1,3]].** The code is the standard CSS code built from the Hamming rows 1010101, 0110011, 0001111 (column k is the binary address of site k). Z checks report H·x and X checks report H·z (`row_syndrome`). Each lane is decoded by the standard syndrome lookup (site s1 + 2·s2 + 4·s3; zero syndrome: no correction), proved exact for at most one error per lane (`one_error`). `steane_exact` and `measured_exact` state the syndrome, correction and residual outputs for arbitrary streams at every time. The recovery theorems assume ideal stabilizer outcomes and at most one affected site (X, Y or Z); measurement noise and fault tolerance are not modeled. The quantum statements use amplitude tables over the 128 basis labels with phases i^a(−1)^b, on which Paulis act as signed permutations (convention i^{x·z} X^x Z^z).
- **Arithmetic.** Values are exact integers with a rounding function applied at every node. Attention is strictly causal rightmost hard-max (a later row with an equal score replaces the earlier one), starting from score 0 and value 0; it is not softmax. The format model rounds integers to nearest-even with the format's fraction bits, saturates E2M1 at ±6 and does not model fractional inputs, subnormals, infinities, NaN or the E4M3 maximum; these do not arise, because every reachable value is an integer in [−2, 2]. Floating-point accumulation order on a device is not modeled.
- **Packed weights.** Lean proves that the coefficient-free routes plus the packed nibble stream reconstruct the compiled network and preserve its outputs (`packed_boot`, `packed_sound`). The files in `weights/` are emitted by `Export.lean`: `lake env lean --run Export.lean 0 2 4 6` reproduces `weights/compiled.json` byte for byte, and `sparse.e2m1` is the concatenation of its `packed` lists. The dense interchange files `dense.e2m1`, `block.e4m3` and `tensor.f32le` are derived layouts outside the Lean proofs.
- **Hardware.** A separate hardware parity record executed the unmodified `dense.e2m1`/`block.e4m3` weights on one NVIDIA GB10 (sm_121a): all four projection types ran as OMMA.SF block-scaled E2M1 tensor-core instructions with E2M1 activations and FP32 accumulation, and ReLU, residual addition and rightmost hard-max attention ran on FP32 CUDA cores. On the 39,317-case parity suite (inputs sha256 196f550b…) its outputs matched the Lean-evaluated expected outputs in all 581,205 bits (0 mismatches; outputs file sha256 2b78efc6…), and the one-weight negative control (`dense.e2m1` byte 1712, +1 → 0) failed as required with 43 mismatches. Lean certifies the exact E2M1 mathematical semantics; the receipt certifies empirical parity on that tested suite and single GB10 device only.

## Weight files

- `sparse.e2m1`: the four packed streams in the order dyck2, steane, measured, clause (byte offsets 0, 141, 607, 929). Each byte holds two coefficients, the lower address in the low nibble. Bit 3 of a nibble is the sign and bits 0–2 index the E2M1 magnitudes 0, 0.5, 1, 1.5, 2, 3, 4, 6; only the nibbles 0x0, 0x2, 0x4 and 0xA (0, 1, 2, −1) occur.
- `compiled.json`: per network, the numerical layers (doubled integer codes), the routes and the packed list.
- `dense.e2m1`, `layout.json`: row-major dense matrices padded to 32 scalars per row; `block.e4m3`: one E4M3 scale 0x38 (1.0) per 16 padded scalars; `tensor.f32le`: one FP32 scale 1.0 per matrix.
- Interface: wire 0 is scratch and source register j is wire j+1; present L input rows followed by one zero row and read row L. Dyck-2 rows are (open bit, square bit) with output register 26; the Steane networks take the X and Z components (frame) or the Z and X check bits (measured) in registers 0 and 1, with lane outputs in registers 2j and 2j+1.

## Verification record

- Lean 4.37.0 checks on x86_64 and aarch64: clean build without warnings; all 34 theorems depend only on the three standard axioms; each reference statement type-checks as the type of the proved constant; the exporter reproduces `weights/compiled.json` byte for byte; Lean evaluation of the 39,317-case parity suite (581,205 output bits, sha256 2b78efc6…) matches the compiled networks; fresh kernel replay with `leanchecker` passes.
- Mutation tests: 38 false variants of the theorem statements and 21 false variants of the definitions are all rejected; 61 further automated mutants are all rejected. Two deliberate changes to modelling choices that no theorem constrains (the rounding tie rule and the E2M1 saturation level) are accepted, as expected.
- The released Lean sources are those checked in a separate frozen-package run.

## Build and check

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh VerifiedCoprocessor.Solution
lake env lean --run Export.lean 0 2 4 6 | cmp - weights/compiled.json
```

## Related work

- D. Lindner et al., Tracr: Compiled Transformers as a Laboratory for Interpretability, arXiv:2301.05062.
- P. Shaw et al., ALTA: Compiler-Based Analysis of Transformers, arXiv:2410.18077.
- A. Yang and D. Chiang, Counting Like Transformers: Compiling Temporal Counting Logic Into Softmax Transformers, arXiv:2404.04393.
- H. Jiang, M. Hague, P. Rümmer and A. W. Lin, Synthesis and Verification of Transformer Programs, arXiv:2602.16473.
- Y. Mehta et al., Interpretable weight-space programming builds transparent transformers and brain encoding models, arXiv:2611.18114.
- K. Crick, Certified Weight-Space Programming in Hardware-Native E2M1 (NVFP4), doi:10.5281/zenodo.25392967.
- Learned decoders for stabilizer codes: G. Torlai and R. G. Melko, doi:10.1103/PhysRevLett.119.030501 (arXiv:1610.04238); S. Krastanov and L. Jiang, doi:10.1038/s41598-017-11266-1 (arXiv:1705.09334); C. Chamberland and P. Ronagh, doi:10.1088/2058-9565/aad1f7 (arXiv:1802.06441), which includes the Steane code; J. Bausch et al., doi:10.1038/s41586-024-08148-8 (arXiv:2310.05900); L. Bödeker et al., doi:10.1002/qute.202500158 (arXiv:2502.20269); Z. Wang et al., arXiv:2612.02250. These decoders are trained and evaluated statistically; the networks here are compiled, untrained and proved exact.

**Search scope:** No prior Lean 4 formalization of exact E2M1 transformer circuits for depth-≤2 Dyck-2 recognition or Steane-code syndrome decoding was found in dated searches of arXiv (December 18, 2026); absence of a hit does not establish global priority. Priority unassessed.

## License

Apache License 2.0; see `LICENSE`.

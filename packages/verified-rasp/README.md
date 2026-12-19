# VerifiedRASP: verified compilation of bit-register sequence programs to E2M1-weight hard-attention layers

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)

This package contains Lean 4 proofs (Lean 4.37.0, core library only, no Lake dependencies) about a deterministic compiler. The compiler maps every program of a small sequence language to sparse residual layers. Each layer is either one rightmost hard-attention head over strictly earlier rows or one ReLU feed-forward update. Every emitted parameter is an E2M1 value. The package also gives a static rounding certificate, four compiled benchmarks, and sharp results for one comparison architecture. Every result applies only to the model class stated with it.

**What "E2M1" means here:** E2M1 is the *weight storage format*. Every stored parameter is an E2M1 value. Activations and intermediates are **not** certified in 4-bit precision. They are exact under any integer rounding rule that fixes [−80, 80] for the benchmarks (exact arithmetic, BF16, binary16 or binary32), or [−b, b] for the general certificate. No theorem covers E2M1 (4-bit) rounding of activations.

## Building and checking

```sh
lake build
lake env leanchecker --fresh VerifiedRASP.Solution
lake env lean tests/Audit.lean
lake env lean tests/Example.lean
```

`tests/Audit.lean` prints the axioms of the 28 main theorems, which are indexed in `VerifiedRASP/Solution.lean`. Each one depends only on `propext`, `Classical.choice` and `Quot.sound`, or on a subset of them. `lake env lean tests/Export.lean` regenerates `weights/compiled.json`.

## What is proved

### Source language, compiler and exactness
A program is a list of instructions over `n` integer channels:
- `set d m f` writes an affine form with coefficients and bias in {−1, 0, 1}, optionally passed through ReLU or a 0/1 clip;
- `select_last_where d k v` adds the channel-`v` value of the newest strictly earlier position whose channel `k` is positive, or 0 if there is none.

The results:
- `compile_sound`, `compile_dyadic`, `compile_prefix`, `compile_append`: for every program and every integer input stream, the compiled circuit equals the source interpreter at every position. This holds in exact integer arithmetic, and also in an exact dyadic evaluator. Outputs at positions below L depend only on inputs below L.
- `compile_wf`, `pack_e2m1`, `compile_packed`: every emitted code is twice an E2M1 value and is even, for every program, with no hypotheses. The source language has only coefficients and biases in {−1, 0, 1}, so no threshold or equality constant can produce a bias outside E2M1. The compiler emits only the weights 0, ±1 and ±2. The 4-bit encoding round-trips.
- `compile_rounding_invariant`, `compile_bitwise`:
  - if every node of the expression trees for positions below L is bounded in magnitude by b, then any integer rounding rule that fixes [−b, b] at every literal, weight, sum, product and ReLU reproduces the source exactly;
  - the same holds for any abstract machine whose operations are exact on encodings of integers up to b.
- `automatic_certificate`: from a bound k ≥ 1 on the input magnitudes, a static budget gives such a b for every length.
- `fp_bounds`, `nearest_formats`, `compile_nearest`, `bf16_limit`: an integer rounding rule that is exact on representable 8-, 11- or 24-bit-significand integers fixes [−256, 256], [−2048, 2048] or [−2^24, 2^24], respectively. Round-to-nearest-even with 7, 10 or 23 fraction bits is such a rule. 257 is not representable in 8 significand bits.
- E2M1 is the storage format of the weights. The arithmetic model is an integer rounding rule that fixes the certified range. **There is no theorem about E2M1 rounding of activations or intermediates.**

### Benchmarks
The arithmetic and comparison benchmarks use bit streams fed in order of increasing significance, plus one terminal zero pair. All benchmark results hold for every length L and every rounding rule that fixes [−80, 80]. That includes exact arithmetic, BF16, binary16 and binary32 (`benchmark_formats`, `benchmark_budgets`; the static budgets are 24, 24, 40 and 80).
- `compiled_addition`: the L digits plus the carry give A + B.
- `compiled_subtraction`: the L digits minus 2^L times the borrow give A − B.
- `compiled_comparison`: the terminal readout gives [A < B] and [A = B].
- `compiled_max`: the running maximum of a stream over {0, 1, 2} in threshold encoding.

`weights/` holds the exported networks:
- `compiled.json` and `sparse.e2m1`, which come from Lean;
- `dense.e2m1` and `layout.json`, the same transforms as zero-padded rows of 32 values;
- unit scale files for NVFP4 (`nvfp4.e4m3`, `nvfp4.fp32`) and MXFP4 (`mxfp4.ue8m0`).

The dense, layout and scale files are produced outside Lean. They were checked by an independent decoder.

### Comparison architecture
These results use a position-free model:
- inputs are raw bit pairs with affine input maps;
- hard attention covers strictly earlier rows, with ties going to the newest row;
- each head has an affine score in the key row for a fixed query;
- values are reported without indices;
- the readout is a fixed terminal row.

In this model the tuple (depth, heads per layer, residual width, FFN width) = **(2, 1, 2, 0)** is minimal:
- `comparison_upper`: a two-layer, one-head-per-layer, width-2 network with no FFN units decides [A < B] exactly at every length. Its coefficients are E2M1.
- `comparison_heads`: with no heads, the output is a constant and cannot decide comparison.
- `comparison_depth`: one attention stage cannot decide comparison, even when the output sees the winning raw pair for every affine score at once. This holds over any linear order with the stated strict-sum law.
- `comparison_width`, `comparison_width_all_depths`: residual width 1 cannot decide comparison at any fixed number of layers.
  - The rows are scalars. Each refinement may apply an arbitrary function to the row and to the strictly-past summary, which gives the winner for every affine score.
  - The terminal decoder may be an arbitrary function of the terminal summaries.
  - This holds over any linear order with the stated cancellation laws.
  - These width bounds are proved **only for this summary interface**. It has strictly-past attention, no beginning-of-sequence or null row, no positional features, and decoder access to the terminal summaries only. Other attention variants are not covered.
- `width_one_obstruction`, `width_separation`: in a fixed scalar residual block 4x + o·ReLU(wx + b) + 2c (doubled coefficients), one E2M1 ReLU unit cannot produce x + 5·ReLU(x) at x = 0, 1, 2, while two E2M1 units can. A real coefficient 5 would need only one unit.

## Verification receipts
The package was replayed independently on 2026-12-18 from a byte-identical copy of the source archive, with Lean 4.37.0 (commit 8ace68f1):
- **Builds:** x86_64 and aarch64 builds completed with 0 warnings.
- **Kernel replay:** `leanchecker --fresh VerifiedRASP.Solution` passed on both architectures.
- **Axioms:** all 28 theorems are within {propext, Classical.choice, Quot.sound}.
- **Statement match:** the elaborated statements and definitions of all 126 challenge declarations matched exactly.
- **Weights:** codes, packed bytes, dense layout and unit scales were re-derived independently.
- **Mutation tests:**
  - 30 of 30 false statement variants were rejected.
  - 18 of 18 false definition variants were rejected after full rebuilds.
  - 177 broad automated mutants were run. 174 were rejected. The other 3 were classified as 2 semantically equivalent (a `Fin 1` index literal) and 1 weakening of a solution-local helper predicate that does not appear in any stated theorem.

**Hardware:** Executed on one NVIDIA GB10 (sm_121a) with native FP4 tensor-core MMA (OMMA.SF, E2M1 weights and E2M1 activations, unit NVFP4 UE4M3 block scales, FP32 accumulation; ReLU, attention scores and argmax in FP32 on CUDA cores); 7,067/7,067 suite cases (38,430 readout values) matched the Lean-specified values, and the one-weight negative control failed as required (490 mismatches). This is empirical parity on that suite and path only; E2M1 rounding of activations is not covered by the Lean theorems, and Lean certifies the mathematical E2M1-weight semantics and does not model the GPU.

## Scope and limitations
- The only hardware statement is the single GB10 receipt above, scoped to its suite and execution path.
- Lean certifies the exact mathematical semantics of the E2M1-weight circuits. It does not model any GPU microarchitecture.
- Outside the claim: overflow, NaN and infinity, signed-zero behaviour, device tensor layouts and scale swizzling, softmax, and reduction orders other than the expression trees.

## Related work
- Tracr: D. Lindner et al., *Tracr: Compiled Transformers as a Laboratory for Interpretability*, 2023, arXiv:2301.05062.
- ALTA: P. Shaw et al., *ALTA: Compiler-Based Analysis of Transformers*, arXiv:2410.18077v2.
- C-RASP: A. Yang and D. Chiang, *Counting Like Transformers: Compiling Temporal Counting Logic Into Softmax Transformers*, arXiv:2404.04393v2.
- H. Jiang, M. Hague, P. Rümmer and A. W. Lin, *Synthesis and Verification of Transformer Programs (Technical Report)*, arXiv:2602.16473v2.
- iWSP: Y. Mehta et al., *Interpretable weight-space programming builds transparent transformers and brain encoding models*, arXiv:2611.18114v1.
- K. Crick, *Certified Weight-Space Programming in Hardware-Native E2M1 (NVFP4)*, 2026, doi:10.5281/zenodo.25392967.

The public GitHub repository PilferedParrot/certwsp gives Lean 4 specifications and verification benchmarks for weight-space-programmed rule networks. This development addresses a different object.

Palomar registry entry PALOMAR-2026-12-10-000023 formalizes head-complexity results for single-layer multihead attention, with leftmost unique-hard and average-hard attention on Boolean inputs. It uses a different model from the comparison results here.

No prior Lean 4 formalization of a compiler from bit-register sequence programs to E2M1-weight hard-attention layers with a static exact-rounding certificate was found in dated searches of GitHub and Palomar (December 18, 2026); absence of a hit does not establish global priority. The compiler, the rounding certificate, the comparison bounds and the width separation are presented here, and their priority is unassessed.

## Licence
Apache License 2.0, see `LICENSE`.

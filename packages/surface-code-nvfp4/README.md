# SurfaceCodeNVFP4: exact strict-ternary E2M1 network decoders for distance-3 stabilizer codes (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)

This package contains Lean 4 proofs (Lean 4.37.0, core library only, no Lake dependencies) for parallel ReLU networks that decode four distance-3 stabilizer codes. The codes are the rotated surface code [[9,1,3]], the five-qubit code [[5,1,3]], the Steane code [[7,1,3]] and a quantum Hamming code [[15,7,3]]. Every weight is in {−1, 0, +1}. The package also retains, unchanged, an earlier deep compiled decoder and its theorems.

## Building and checking

```sh
lake build SurfaceCodeNVFP4.Solution SurfaceCodeNVFP4.Dense
lake env leanchecker --fresh SurfaceCodeNVFP4.Solution
lake env lean Audit.lean
```

`Audit.lean` prints the axioms of the 11 main theorems. Each uses only axioms among `propext`, `Classical.choice` and `Quot.sound`. Some proofs use `decide +kernel`, which is checked by the Lean kernel and adds no axiom.

## What is proved (`SurfaceCodeNVFP4/Solution.lean`)
The decoder specification is `signal` (the syndrome of a Pauli frame, XOR optional measured sign flips) and `choose`.
- `choose` picks the earliest identity or single-site representative with that syndrome, enumerated by site and then in X, Z, Y order.
- Otherwise it uses the supplied linear right inverse.

The networks are given as expression trees `assembled c i`, one per output coordinate. They are evaluated with per-operation rounding `E.ev (rnd f)`.

- **`compileShallowQEC_exact`.** This covers every code satisfying `Fits` (at most 8 checks and at most 15 taps per check), every rounding format f (E2M1, E4M3, E5M2, BF16, FP16, FP32), every Pauli frame e, every sign list s and every output coordinate i. For each such input the network output equals the specification exactly: the syndrome `signal c e s`, then the bits of `choose c (signal c e s)`.
  - **This is kernel-checked equality with the decoder specification on every input, not only on single-site errors.**
- **`compileShallowQEC_range`.** Every intermediate value is an integer in [−2, 2], so rounding to E2M1 after every operation is exact.
- **`compileShallowQEC_wf`.** All weights are in {−1, 0, +1}.
- **`compileShallowQEC_depth_bound`.** Depth is at most 8.
- **`compileShallowQEC_recovers_all_d3`.** For the identity and every single-site X, Z or Y error, the correction is restored **up to a stabilizer**. This holds both from the frame and from its ideal syndrome. The surface code is degenerate: 28 identity and single-site errors share 24 syndromes.
- **`all_signs`.** For every sign pattern, the chosen correction reproduces that syndrome. It does not guarantee logical recovery for arbitrary faults.
- **`sign_only`, `allDirect` (the 4-layer direct path).** This path takes the measured signs **as given**. Its output equals the full path with a zero frame, for every sign list. Its recovery statement assumes ideal signs, i.e. the syndrome of a single-site error.
- **`allFour`, `allDirect`.** These discharge the hypotheses for the four codes.

**Relation to the retained deep decoder.** That decoder is proved equal to the same specification by `compileQEC_syndrome_exact` and `measured_exact`, which are kept unchanged together with all its other theorems. The shallow and deep decoders therefore compute the same map. This follows by composing the two exactness theorems; it is not a separate theorem.

**Scope.** Code-capacity noise, at most one affected site, and ideal one-round syndromes. Measurement errors, repeated rounds and circuit-level faults (for example hook errors in syndrome extraction, cf. Tomita–Svore) are outside the theorems.

## Weights and the Lean-to-bytes boundary
`weights/` holds the 8-layer full-frame network and `weights/signs/` the 4-layer direct-sign network, as dense E2M1 nibbles with unit scales. FORMAT.md describes the layout; the scripts it mentions are not part of this package.

**The shipped dense bytes are produced from the Lean export by a lowering step outside Lean. The bytes are checked by independent evaluation, not by a kernel proof.**

The independent evaluation decodes the bytes and runs them in exact integers against the specification:
- all sign patterns;
- a factorized check of all inputs;
- the golden vectors;
- random inputs.

## Hardware
Hardware result pending. No hardware execution is claimed in this package.

## Related work
- J. Z. Ye and J. Palsberg, *Parametric Proof-Carrying Compilation for Quantum Error-Correction*, arXiv:2611.12985.
- M. Ehatamm, Y. Lee, X. Wu and R. Tao, *End-to-End Formalization of Quantum Error Correction*, arXiv:2605.16523.
- K. He et al., *QECert: Formal Foundations for Quantum Error-Correction Theory in Lean*, arXiv:2611.05047.
- F. Dehmel and S. Li, *A Symplectic Proof of the Quantum Singleton Bound*, arXiv:2602.20186.
- A. Govindankutty, *Generalised Bit-Vector Abstractions for Formal Verification of Quantum Error-Detection and Entanglement Circuits over {H, X, C-NOT}*, arXiv:2610.03794, doi:10.1007/s42979-026-05395-6.
- Y. Tomita and K. M. Svore, *Low-distance Surface Codes under Realistic Quantum Noise*, arXiv:1404.3747.
- R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*, arXiv:1705.02329 (the Hamming check layout).
- K. Crick, *Certified Weight-Space Programming in Hardware-Native E2M1 (NVFP4)*, 2026, doi:10.5281/zenodo.25392967.

The public GitHub repository GuillaumeLessard/qector-proof certifies a decoder implementation against its reference manual, with Lean and Coq kernel evidence. This package addresses a different object: exact network weights for a decoder specification.

No prior Lean 4 formalization of exact strict-ternary E2M1 network decoders with kernel-checked equality to the decoder specification was found in dated searches of GitHub and Palomar (December 18, 2026); absence of a hit does not establish global priority. The shallow networks and their exactness results are presented here, and their priority is unassessed.

## Licence
Apache License 2.0, see `LICENSE`.

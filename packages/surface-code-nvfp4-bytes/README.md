# SurfaceCodeNVFP4Bytes: kernel-checked link from the shipped dense E2M1 bytes to the SurfaceCodeNVFP4 decoder networks (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)

This is a companion to SurfaceCodeNVFP4 v0.5, which it imports unmodified as a Lake path dependency at `../surface-code-nvfp4`. It uses Lean 4.37.0 and the core library only.

SurfaceCodeNVFP4 v0.5 proves its shallow networks exact, but its dense byte files `weights/dense.e2m1` and `weights/signs/dense.e2m1` are produced by a lowering step outside Lean. This package defines that lowering in Lean, proves it sound, and checks in the kernel that it reproduces the shipped bytes.

## Contents
- **`LowerL3.lean`: the lowering.** It turns the three stage trees of each v0.5 network into dense ternary ReLU layers:
  - `parityStage`, `detectorStage` and `outputStage`;
  - each ReLU node becomes a neuron at its depth;
  - sums are folded into coefficient rows, rows are shared within a layer, and an explicit layer check is applied.

  It also defines the E2M1 nibble encoding.
- **`Sound1`–`Sound8`: `lowerL_sound`.** If `lowerL c signs = some ms` and the decidable well-formedness check `lowerOK c signs` holds, then for every input `x` the dense integer evaluation of `ms` equals, coordinate by coordinate, the v0.5 tree evaluation `(bindInput x (net c signs i)).ev id`. Here `net` is `assembled` (8-layer full frame) or `fromSigns` (4-layer direct signs).
- **`Bytes`, `Final`: the decode lemma.** `fromNibbles` decodes a nibble stream with the shipped layout, using v0.5's `decode4`. It provably inverts the encoding for ternary matrices.
- **`Lits`:** the two shipped `dense.e2m1` files as 128-bit row literals, one list per network.
- **`W_*`, `T_*`, `C_*`:** for each of the 8 networks, the lowering is evaluated by `decide +kernel` in chunks against explicit intermediate key tables. The tables are kernel-checked; the tool that wrote them is not part of this package. The chunks are joined by ordinary proofs into `LOWER_<net> : lowerNibbles c signs = decodeRows lit_<net>`.
- **`F_*`: the end-to-end theorems, for each code c in {surface, perfect, steane, hamming}.**
  - `BYTES_<c>_full`: for every rounding format f, frame e, sign list s and i < m + r, output i of the decoded shipped 8-layer bytes, evaluated on the input bits of `source c e s`, equals `run8 c f e s i`.
  - `BYTES_<c>_direct`: the same for the 4-layer bytes and `run4 c f s i`, for every sign list with `s.length = r`, as in v0.5's `Direct`.
  - `SPEC_<c>_full` / `SPEC_<c>_direct`: these values equal the decoder specification, the syndrome and then the bits of `choose`.

  No hypotheses beyond these appear. `Fits c` and the checks are discharged by the kernel for the four codes.

## Building and checking
Place this directory next to `surface-code-nvfp4` (SurfaceCodeNVFP4 v0.5), then:
```sh
lake build
lake env lean Audit.lean
```
Every listed theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The proofs use `decide +kernel`; there is no `native_decide`.

## What remains outside the kernel
1. **File to literal.** That `Lits.lean` holds exactly the bytes of the shipped `dense.e2m1` files, and that each `layout_<net>` equals the shipped `layout.json`, is checked by an external byte comparison, not inside Lean.
2. **Definitions under review.** `denseEval` (exact-integer ReLU layers, bias column last), `fromNibbles` and `decodeRows` (16-byte little-endian rows, low nibble then high nibble, E2M1 codes via `decode4`) are definitions to be reviewed against the hardware data layout. Block scales are not modelled; the shipped scales are all 1.0.
3. **Scope.** The scope is the scope of SurfaceCodeNVFP4 v0.5: code-capacity noise, single-site errors, ideal one-round syndromes; the direct path takes the signs as given.

## Licence
Apache License 2.0, see `LICENSE`.

# Silon Cubed Decoders: One Shared Strictly Ternary E2M1 Tile for the Generalized Shor [[49,1,7]] Code and a Kernel-Checked Quantum Golay [[23,1,7]] Lookup (Lean 4)

Keven Crick · ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205) · Apache-2.0 · Lean 4.37.0, core library only

This package holds two quantum error-correction decoders, their Lean 4 proofs (pure `Init`, zero external packages), and their packed 4-bit E2M1 weight files.

## Contents

| Path | Content |
|---|---|
| `qec49/Challenge.lean` (71 lines) | The statement `Shor49.Goal (m : Tile)`. |
| `qec49/Solution.lean` (100 lines) | The 16-row sparse ternary `tile` literal and the proof `Shor49.solution : Shor49.Goal Shor49.tile`. |
| `qec49/Audit.lean` | `#check` and `#print axioms`. |
| `proofs/Family.lean` (109 lines) | Repetition recovery for every odd length (`Repetition.recover`) and a count inequality (`Repetition.margin`). |
| `proofs/Golay.lean` (97 lines) | The 2,048-entry quantum Golay recovery table (`Golay.decoded`), the gated cofactor and readout identity, and joint X/Z bit recovery (`Golay.both`). |
| `weights/shor49/` | The shared tile: `dense.e2m1` (512 B), `block.e4m3` (64 B), `input.e4m3` (4 B), and the integer trace `prefixes.bin` (327,680 B). |
| `weights/` | The Golay network: `dense.e2m1` (57 tiles, 29,184 B), `block.e4m3` (3,648 B), `input.e4m3` (4 B). |
| `tools/check.py` | Included verification script: byte-level and code-level checks outside Lean (Python 3 standard library). |

## Generalized Shor [[49,1,7]]: one 16 × 64 tile, five stages

**The code.**
- Number the sites 7r + c.
- Each row has six Z checks pairing column 0 with every other column. There are six X checks, each acting on row 0 and one other row.
- The 42 Z checks and 6 X checks commute and leave one logical qubit. A full X row and a Z column are anticommuting logical operators of weight 7.

**Decoding.**
- Decoding splits into eight length-7 repetition problems: seven X rows plus the Z-row parity word. All eight share the same 6-bit syndrome map, s = u XOR (c repeated six times).
- The center bit is the majority m = [weight(s) ≥ 4]. The remaining bits are s_i XOR m.

**The network.**
- One physical 16 × 64 strictly ternary tile computes this map in five stages.
- The stages have disjoint input windows (K columns 0–6, 7–19, 20–32, 33–41 and 42–54) and constant unit rails in stages 1–3. The output is the indicator of a strictly positive dot product.
- Weights are E2M1 nibbles in {0, +1, −1} (codes 0, 2, 10, even columns in the low nibble), with unit E4M3 block scales (0x38).
- The parameter data total 580 bytes = 512 + 64 + 4.

**Main theorem (`Shor49.solution : Shor49.Goal Shor49.tile`).** The tile is well-formed (16 rows; strictly ordered columns below 64; weights ±1). Every 6-bit syndrome evaluates with every ordered partial sum in [−2, 2] and bounded stage outputs. For every Pauli of support at most 3 (a Y counts once), the tile decoder returns the canonical frame: the 7 X rows exactly, and the Z-row parity word. The proof uses `decide +kernel` on the 64 syndromes and 128 row words, then a general argument over all Paulis.

**Axioms.** `Shor49.solution` depends on `{propext, Classical.choice, Quot.sound}`, and `Shor49.network` on `{propext, Classical.choice}`.

## Repetition family (`proofs/Family.lean`)

`Repetition.recover` proves, for every t, that a threshold counter built from one exact strict-ternary gate recovers a length-(2t+1) repetition word with at most t errors from its syndrome. `Repetition.margin` proves the entry-versus-gate count inequality 2·2^k·(n² + 3n) ≤ 2^n for n = 12 + 4k. Both depend on `{propext, Classical.choice, Quot.sound}`.

## Quantum Golay [[23,1,7]] (`proofs/Golay.lean`)

**The code.**
- The binary generator polynomial is x¹¹ + x⁹ + x⁷ + x⁶ + x⁵ + x + 1, with parity-check columns x^i modulo it.
- The [23,11] check code is self-orthogonal, so the CSS code is [[23,1,7]].
- Every 11-bit syndrome has a unique leader of weight at most 3.

**What Lean proves.**
- `Golay.decoded`: the serialized `words` table returns the correct mask for every ordered support of size at most 3, padded with sentinel 23.
- `Golay.gated` and `Golay.readPrefix`: the abstract gated cofactor and readout identity.
- `Golay.both`: joint recovery of the X and Z correction bits.
- All depend on `{propext, Classical.choice, Quot.sound}`.

**The network.** The 57-tile, four-stage network in `weights/` (32,836 parameter bytes = 29,184 + 3,648 + 4) is checked outside Lean by `tools/check.py`. It equals the Lean `words` table on all 2,048 syndromes, with every ordered partial sum in [−2, 2]. The joint promise (at most 3 X sites and at most 3 Z sites) covers 2,048² = 4,194,304 pairs.

## Checks outside Lean (`tools/check.py`)

- **Bytes:** the tile bytes equal the Lean `tile` literal.
- **Syndromes:** all 64 syndromes follow the majority rule.
- **Exhaustive recovery:** all 508,180 Paulis of support at most 3 (1 + 147 + 10,584 + 497,448) are recovered with 0 mismatches.
- **Negative controls:** two each change 224,279 cases. One toggles the sign of row 0 at K = 42; the other zeroes row 0's weight scale for K = 32–47.
- **Trace:** `prefixes.bin` equals the recomputed partial sums.
- **Code facts:** the Shor and Golay code facts listed above hold.
- **Golay network:** the 57-tile network equals the Lean table on all 2,048 syndromes.

## Scope and disclosures

1. **Ideal syndromes only.** There is no noisy measurement history, repeated rounds, circuit-level faults or fault-tolerant extraction.
2. **Abstract model.** Lean's `Pauli` / `syndrome` / `canonical` are a row-word and parity abstraction of the generalized Shor code. The stabilizer group, commutation, k and d are not in Lean; they are checked by `tools/check.py`.
3. **The Z correction is modulo within-row even-weight Z** (= the Z stabilizers), not exact.
4. **Bytes ≠ kernel proof.** The packed weights equal the Lean literal by external comparison (`tools/check.py`), not by a Lean theorem.
5. **Competitors may beat the network.** The 64 B LUT is smaller and popcount + XOR needs no table; no speed advantage is demonstrated.
   - A shared **64-byte lookup table** (2^6 entries, invoked 8 times) is **smaller** than the 580-B tile.
   - **Direct popcount + XOR** needs **no table at all**.
   - **No runtime of any kind is reported here**, so the network has **no demonstrated speed advantage**. The "~32× smaller than 18.2 KiB" figure compares parameter bytes with an approximate, not-remeasured earlier network, and implies no speedup.
   - The "28 TiB dense table" is an unfactored strawman; a fair baseline uses the row structure.
   - **The same applies to Golay:** an 8 KiB shared table and a flat table are reference competitors, and no measurement is reported.
6. **No GPU evidence.** No device run is part of this package. Device parity, controls and timing are all **open**.
7. **`Family.lean`** proves recovery and a count inequality for arbitrary t. It is not a compiled network for t > 3, and not a lower bound against other decoders.
8. **Golay:** the Lean covers the table and an abstract gated-readout identity. The 57-tile network forward pass is checked **outside Lean** (`tools/check.py`, all 2,048 syndromes against the Lean table). The joint promise (≤ 3 X sites and ≤ 3 Z sites independently) includes some physical errors of weight > 3.
9. **Out of scope:** only the two decoders are included; other components of the source distribution are not part of this package.
10. **Wording:** no priority, speed or record claim is made.

## Build and check (Lean 4.37.0)

```sh
(cd qec49 && lake build && lake env leanchecker --fresh Solution)
(cd proofs && LEAN_PATH=. lean -o Family.olean Family.lean && LEAN_PATH=. lean -o Golay.olean Golay.lean \
  && LEAN_PATH=. leanchecker --fresh Family && LEAN_PATH=. leanchecker --fresh Golay)
python3 tools/check.py
sha256sum -c SHA256SUMS
```

The `qec49` build prints the `Audit.lean` axiom report. `Family.lean` and `Golay.lean` print their own `#print axioms` lines.

## Related work

- **Codes:**
  - Error Correction Zoo, [generalized Shor code](https://errorcorrectionzoo.org/c/generalized_shor) and [quantum Golay code](https://errorcorrectionzoo.org/c/qubit_golay);
  - QGEC: Quantum Golay Code Error Correction, arXiv:2512.11307;
  - Loss-tolerant all-photonic quantum repeater with generalized Shor code, arXiv:2203.07979.
- **Verification of quantum error correction:**
  - QECV: Quantum Error Correction Verification, arXiv:2111.13728;
  - QECert, arXiv:2611.05047;
  - QECLean, arXiv:2611.21236;
  - PC-QEC, arXiv:2611.12985;
  - End-to-End Formalization of Quantum Error Correction, arXiv:2605.16523.

**Search scope:** Dated arXiv search (December 18, 2026): a Lean 4 formalization of a single shared strictly ternary E2M1 tile decoder for the generalized Shor [[49,1,7]] code, or of a kernel-checked quantum Golay [[23,1,7]] lookup identity, is not stated in the audited works. Absence of a hit does not establish priority; priority unassessed.

## License

Apache License 2.0; see `LICENSE` and `NOTICE`.

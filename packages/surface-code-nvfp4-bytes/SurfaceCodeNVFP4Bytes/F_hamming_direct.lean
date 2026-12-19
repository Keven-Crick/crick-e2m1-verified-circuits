import SurfaceCodeNVFP4Bytes.C_hamming_direct
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_hamming_direct : List (Nat × Nat) := [(16, 9), (32, 17), (256, 33), (38, 257)]

theorem L_hamming_direct : lowerL hamming true = some (mats hamming true fin_hamming_direct) :=
  lowerL_eq hamming true _ _ _ _ _ _ _ (rfl : front hamming true = some (signTC hamming, st0)) H_dhamming_direct H_ohamming_direct T_fin_hamming_direct

theorem OK_hamming_direct : lowerOK hamming true = true := by
  unfold lowerOK; rw [@finState_eq hamming true _ _ _ _ _ _ (rfl : front hamming true = some (signTC hamming, st0)) H_dhamming_direct H_ohamming_direct]; decide +kernel

theorem D_hamming_direct : entriesOK (mats hamming true fin_hamming_direct) = true ∧ rowsOK (mats hamming true fin_hamming_direct) = true ∧ shape (mats hamming true fin_hamming_direct) = layout_hamming_direct := by
  decide +kernel

/-- The shipped 4-layer hamming bytes (signs as given), decoded, compute `run4` for every format and sign list of length r. -/
theorem BYTES_hamming_direct (f : Format) (s : List Bool) (hs : s.length = hamming.rows.length) (i : Nat) (hi : i < m hamming + hamming.rows.length) :
    (denseEval (fromNibbles layout_hamming_direct (decodeRows lit_hamming_direct)) (inputVec hamming true (bit s)))[i]? = some (run4 hamming f s i) :=
  bytes_direct hamming (by decide +kernel) lit_hamming_direct layout_hamming_direct _ L_hamming_direct OK_hamming_direct LOWER_hamming_direct D_hamming_direct.1 D_hamming_direct.2.1 D_hamming_direct.2.2 f s hs i hi

/-- ... equal to the full path on a zero frame (v0.5 `sign_only`), hence to the decoder specification. -/
theorem SPEC_hamming_direct (f : Format) (s : List Bool) (hs : s.length = hamming.rows.length) (i : Nat) (hi : i < m hamming + hamming.rows.length) :
    (denseEval (fromNibbles layout_hamming_direct (decodeRows lit_hamming_direct)) (inputVec hamming true (bit s)))[i]? = some (bv (field hamming i (signal hamming 0 s))) := by
  rw [BYTES_hamming_direct f s hs i hi, (allDirect.2.2.2.1 f s i hs).2.2.2, compileShallowQEC_exact hamming (by decide +kernel)]

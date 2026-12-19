import SurfaceCodeNVFP4Bytes.C_steane_direct
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_steane_direct : List (Nat × Nat) := [(12, 7), (20, 13), (64, 21), (20, 65)]

theorem L_steane_direct : lowerL steane true = some (mats steane true fin_steane_direct) :=
  lowerL_eq steane true _ _ _ _ _ _ _ (rfl : front steane true = some (signTC steane, st0)) H_dsteane_direct H_osteane_direct T_fin_steane_direct

theorem OK_steane_direct : lowerOK steane true = true := by
  unfold lowerOK; rw [@finState_eq steane true _ _ _ _ _ _ (rfl : front steane true = some (signTC steane, st0)) H_dsteane_direct H_osteane_direct]; decide +kernel

theorem D_steane_direct : entriesOK (mats steane true fin_steane_direct) = true ∧ rowsOK (mats steane true fin_steane_direct) = true ∧ shape (mats steane true fin_steane_direct) = layout_steane_direct := by
  decide +kernel

/-- The shipped 4-layer steane bytes (signs as given), decoded, compute `run4` for every format and sign list of length r. -/
theorem BYTES_steane_direct (f : Format) (s : List Bool) (hs : s.length = steane.rows.length) (i : Nat) (hi : i < m steane + steane.rows.length) :
    (denseEval (fromNibbles layout_steane_direct (decodeRows lit_steane_direct)) (inputVec steane true (bit s)))[i]? = some (run4 steane f s i) :=
  bytes_direct steane (by decide +kernel) lit_steane_direct layout_steane_direct _ L_steane_direct OK_steane_direct LOWER_steane_direct D_steane_direct.1 D_steane_direct.2.1 D_steane_direct.2.2 f s hs i hi

/-- ... equal to the full path on a zero frame (v0.5 `sign_only`), hence to the decoder specification. -/
theorem SPEC_steane_direct (f : Format) (s : List Bool) (hs : s.length = steane.rows.length) (i : Nat) (hi : i < m steane + steane.rows.length) :
    (denseEval (fromNibbles layout_steane_direct (decodeRows lit_steane_direct)) (inputVec steane true (bit s)))[i]? = some (bv (field steane i (signal steane 0 s))) := by
  rw [BYTES_steane_direct f s hs i hi, (allDirect.2.2.1.1 f s i hs).2.2.2, compileShallowQEC_exact steane (by decide +kernel)]

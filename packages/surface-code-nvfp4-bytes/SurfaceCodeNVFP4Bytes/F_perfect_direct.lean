import SurfaceCodeNVFP4Bytes.C_perfect_direct
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_perfect_direct : List (Nat × Nat) := [(8, 5), (16, 9), (16, 17), (14, 17)]

theorem L_perfect_direct : lowerL perfect true = some (mats perfect true fin_perfect_direct) :=
  lowerL_eq perfect true _ _ _ _ _ _ _ (rfl : front perfect true = some (signTC perfect, st0)) H_dperfect_direct H_operfect_direct T_fin_perfect_direct

theorem OK_perfect_direct : lowerOK perfect true = true := by
  unfold lowerOK; rw [@finState_eq perfect true _ _ _ _ _ _ (rfl : front perfect true = some (signTC perfect, st0)) H_dperfect_direct H_operfect_direct]; decide +kernel

theorem D_perfect_direct : entriesOK (mats perfect true fin_perfect_direct) = true ∧ rowsOK (mats perfect true fin_perfect_direct) = true ∧ shape (mats perfect true fin_perfect_direct) = layout_perfect_direct := by
  decide +kernel

/-- The shipped 4-layer perfect bytes (signs as given), decoded, compute `run4` for every format and sign list of length r. -/
theorem BYTES_perfect_direct (f : Format) (s : List Bool) (hs : s.length = perfect.rows.length) (i : Nat) (hi : i < m perfect + perfect.rows.length) :
    (denseEval (fromNibbles layout_perfect_direct (decodeRows lit_perfect_direct)) (inputVec perfect true (bit s)))[i]? = some (run4 perfect f s i) :=
  bytes_direct perfect (by decide +kernel) lit_perfect_direct layout_perfect_direct _ L_perfect_direct OK_perfect_direct LOWER_perfect_direct D_perfect_direct.1 D_perfect_direct.2.1 D_perfect_direct.2.2 f s hs i hi

/-- ... equal to the full path on a zero frame (v0.5 `sign_only`), hence to the decoder specification. -/
theorem SPEC_perfect_direct (f : Format) (s : List Bool) (hs : s.length = perfect.rows.length) (i : Nat) (hi : i < m perfect + perfect.rows.length) :
    (denseEval (fromNibbles layout_perfect_direct (decodeRows lit_perfect_direct)) (inputVec perfect true (bit s)))[i]? = some (bv (field perfect i (signal perfect 0 s))) := by
  rw [BYTES_perfect_direct f s hs i hi, (allDirect.2.1.1 f s i hs).2.2.2, compileShallowQEC_exact perfect (by decide +kernel)]

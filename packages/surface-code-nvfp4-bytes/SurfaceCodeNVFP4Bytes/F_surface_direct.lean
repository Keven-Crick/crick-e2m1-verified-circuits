import SurfaceCodeNVFP4Bytes.C_surface_direct
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_surface_direct : List (Nat × Nat) := [(16, 9), (32, 17), (256, 33), (26, 257)]

theorem L_surface_direct : lowerL surface true = some (mats surface true fin_surface_direct) :=
  lowerL_eq surface true _ _ _ _ _ _ _ (rfl : front surface true = some (signTC surface, st0)) H_dsurface_direct H_osurface_direct T_fin_surface_direct

theorem OK_surface_direct : lowerOK surface true = true := by
  unfold lowerOK; rw [@finState_eq surface true _ _ _ _ _ _ (rfl : front surface true = some (signTC surface, st0)) H_dsurface_direct H_osurface_direct]; decide +kernel

theorem D_surface_direct : entriesOK (mats surface true fin_surface_direct) = true ∧ rowsOK (mats surface true fin_surface_direct) = true ∧ shape (mats surface true fin_surface_direct) = layout_surface_direct := by
  decide +kernel

/-- The shipped 4-layer surface bytes (signs as given), decoded, compute `run4` for every format and sign list of length r. -/
theorem BYTES_surface_direct (f : Format) (s : List Bool) (hs : s.length = surface.rows.length) (i : Nat) (hi : i < m surface + surface.rows.length) :
    (denseEval (fromNibbles layout_surface_direct (decodeRows lit_surface_direct)) (inputVec surface true (bit s)))[i]? = some (run4 surface f s i) :=
  bytes_direct surface (by decide +kernel) lit_surface_direct layout_surface_direct _ L_surface_direct OK_surface_direct LOWER_surface_direct D_surface_direct.1 D_surface_direct.2.1 D_surface_direct.2.2 f s hs i hi

/-- ... equal to the full path on a zero frame (v0.5 `sign_only`), hence to the decoder specification. -/
theorem SPEC_surface_direct (f : Format) (s : List Bool) (hs : s.length = surface.rows.length) (i : Nat) (hi : i < m surface + surface.rows.length) :
    (denseEval (fromNibbles layout_surface_direct (decodeRows lit_surface_direct)) (inputVec surface true (bit s)))[i]? = some (bv (field surface i (signal surface 0 s))) := by
  rw [BYTES_surface_direct f s hs i hi, (allDirect.1.1 f s i hs).2.2.2, compileShallowQEC_exact surface (by decide +kernel)]

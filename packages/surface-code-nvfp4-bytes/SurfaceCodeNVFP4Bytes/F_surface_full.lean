import SurfaceCodeNVFP4Bytes.C_surface_full
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_surface_full : List (Nat × Nat) := [(32, 27), (20, 33), (12, 21), (8, 13), (16, 9), (32, 17), (256, 33), (26, 257)]

theorem L_surface_full : lowerL surface false = some (mats surface false fin_surface_full) :=
  lowerL_eq surface false _ _ _ _ _ _ _ (H_psurface_full : front surface false = some (_, _)) H_dsurface_full H_osurface_full T_fin_surface_full

theorem OK_surface_full : lowerOK surface false = true := by
  unfold lowerOK; rw [@finState_eq surface false _ _ _ _ _ _ (H_psurface_full : front surface false = some (_, _)) H_dsurface_full H_osurface_full]; decide +kernel

theorem D_surface_full : entriesOK (mats surface false fin_surface_full) = true ∧ rowsOK (mats surface false fin_surface_full) = true ∧ shape (mats surface false fin_surface_full) = layout_surface_full := by
  decide +kernel

/-- The shipped 8-layer surface bytes, decoded, compute `run8` for every format, frame and sign list. -/
theorem BYTES_surface_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m surface + surface.rows.length) :
    (denseEval (fromNibbles layout_surface_full (decodeRows lit_surface_full)) (inputVec surface false (source surface e s)))[i]? = some (run8 surface f e s i) :=
  bytes_full surface (by decide +kernel) lit_surface_full layout_surface_full _ L_surface_full OK_surface_full LOWER_surface_full D_surface_full.1 D_surface_full.2.1 D_surface_full.2.2 f e s i hi

/-- ... and therefore the decoder specification (syndrome, then the chosen correction). -/
theorem SPEC_surface_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m surface + surface.rows.length) :
    (denseEval (fromNibbles layout_surface_full (decodeRows lit_surface_full)) (inputVec surface false (source surface e s)))[i]? = some (bv (field surface i (signal surface e s))) := by
  rw [BYTES_surface_full f e s i hi, compileShallowQEC_exact surface (by decide +kernel)]

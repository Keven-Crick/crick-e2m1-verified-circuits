import SurfaceCodeNVFP4Bytes.C_steane_full
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_steane_full : List (Nat × Nat) := [(26, 21), (14, 27), (12, 15), (6, 13), (12, 7), (20, 13), (64, 21), (20, 65)]

theorem L_steane_full : lowerL steane false = some (mats steane false fin_steane_full) :=
  lowerL_eq steane false _ _ _ _ _ _ _ (H_psteane_full : front steane false = some (_, _)) H_dsteane_full H_osteane_full T_fin_steane_full

theorem OK_steane_full : lowerOK steane false = true := by
  unfold lowerOK; rw [@finState_eq steane false _ _ _ _ _ _ (H_psteane_full : front steane false = some (_, _)) H_dsteane_full H_osteane_full]; decide +kernel

theorem D_steane_full : entriesOK (mats steane false fin_steane_full) = true ∧ rowsOK (mats steane false fin_steane_full) = true ∧ shape (mats steane false fin_steane_full) = layout_steane_full := by
  decide +kernel

/-- The shipped 8-layer steane bytes, decoded, compute `run8` for every format, frame and sign list. -/
theorem BYTES_steane_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m steane + steane.rows.length) :
    (denseEval (fromNibbles layout_steane_full (decodeRows lit_steane_full)) (inputVec steane false (source steane e s)))[i]? = some (run8 steane f e s i) :=
  bytes_full steane (by decide +kernel) lit_steane_full layout_steane_full _ L_steane_full OK_steane_full LOWER_steane_full D_steane_full.1 D_steane_full.2.1 D_steane_full.2.2 f e s i hi

/-- ... and therefore the decoder specification (syndrome, then the chosen correction). -/
theorem SPEC_steane_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m steane + steane.rows.length) :
    (denseEval (fromNibbles layout_steane_full (decodeRows lit_steane_full)) (inputVec steane false (source steane e s)))[i]? = some (bv (field steane i (signal steane e s))) := by
  rw [BYTES_steane_full f e s i hi, compileShallowQEC_exact steane (by decide +kernel)]

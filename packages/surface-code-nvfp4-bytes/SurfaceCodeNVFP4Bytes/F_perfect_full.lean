import SurfaceCodeNVFP4Bytes.C_perfect_full
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_perfect_full : List (Nat × Nat) := [(19, 15), (11, 20), (8, 12), (4, 9), (8, 5), (16, 9), (16, 17), (14, 17)]

theorem L_perfect_full : lowerL perfect false = some (mats perfect false fin_perfect_full) :=
  lowerL_eq perfect false _ _ _ _ _ _ _ (H_pperfect_full : front perfect false = some (_, _)) H_dperfect_full H_operfect_full T_fin_perfect_full

theorem OK_perfect_full : lowerOK perfect false = true := by
  unfold lowerOK; rw [@finState_eq perfect false _ _ _ _ _ _ (H_pperfect_full : front perfect false = some (_, _)) H_dperfect_full H_operfect_full]; decide +kernel

theorem D_perfect_full : entriesOK (mats perfect false fin_perfect_full) = true ∧ rowsOK (mats perfect false fin_perfect_full) = true ∧ shape (mats perfect false fin_perfect_full) = layout_perfect_full := by
  decide +kernel

/-- The shipped 8-layer perfect bytes, decoded, compute `run8` for every format, frame and sign list. -/
theorem BYTES_perfect_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m perfect + perfect.rows.length) :
    (denseEval (fromNibbles layout_perfect_full (decodeRows lit_perfect_full)) (inputVec perfect false (source perfect e s)))[i]? = some (run8 perfect f e s i) :=
  bytes_full perfect (by decide +kernel) lit_perfect_full layout_perfect_full _ L_perfect_full OK_perfect_full LOWER_perfect_full D_perfect_full.1 D_perfect_full.2.1 D_perfect_full.2.2 f e s i hi

/-- ... and therefore the decoder specification (syndrome, then the chosen correction). -/
theorem SPEC_perfect_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m perfect + perfect.rows.length) :
    (denseEval (fromNibbles layout_perfect_full (decodeRows lit_perfect_full)) (inputVec perfect false (source perfect e s)))[i]? = some (bv (field perfect i (signal perfect e s))) := by
  rw [BYTES_perfect_full f e s i hi, compileShallowQEC_exact perfect (by decide +kernel)]

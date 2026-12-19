import SurfaceCodeNVFP4Bytes.C_hamming_full
import SurfaceCodeNVFP4Bytes.Final
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000

/-- (rows, cols) per layer, as in the shipped layout.json -/
def layout_hamming_full : List (Nat × Nat) := [(62, 39), (34, 63), (18, 35), (16, 19), (16, 17), (32, 17), (256, 33), (38, 257)]

theorem L_hamming_full : lowerL hamming false = some (mats hamming false fin_hamming_full) :=
  lowerL_eq hamming false _ _ _ _ _ _ _ (H_phamming_full : front hamming false = some (_, _)) H_dhamming_full H_ohamming_full T_fin_hamming_full

theorem OK_hamming_full : lowerOK hamming false = true := by
  unfold lowerOK; rw [@finState_eq hamming false _ _ _ _ _ _ (H_phamming_full : front hamming false = some (_, _)) H_dhamming_full H_ohamming_full]; decide +kernel

theorem D_hamming_full : entriesOK (mats hamming false fin_hamming_full) = true ∧ rowsOK (mats hamming false fin_hamming_full) = true ∧ shape (mats hamming false fin_hamming_full) = layout_hamming_full := by
  decide +kernel

/-- The shipped 8-layer hamming bytes, decoded, compute `run8` for every format, frame and sign list. -/
theorem BYTES_hamming_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m hamming + hamming.rows.length) :
    (denseEval (fromNibbles layout_hamming_full (decodeRows lit_hamming_full)) (inputVec hamming false (source hamming e s)))[i]? = some (run8 hamming f e s i) :=
  bytes_full hamming (by decide +kernel) lit_hamming_full layout_hamming_full _ L_hamming_full OK_hamming_full LOWER_hamming_full D_hamming_full.1 D_hamming_full.2.1 D_hamming_full.2.2 f e s i hi

/-- ... and therefore the decoder specification (syndrome, then the chosen correction). -/
theorem SPEC_hamming_full (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m hamming + hamming.rows.length) :
    (denseEval (fromNibbles layout_hamming_full (decodeRows lit_hamming_full)) (inputVec hamming false (source hamming e s)))[i]? = some (bv (field hamming i (signal hamming e s))) := by
  rw [BYTES_hamming_full f e s i hi, compileShallowQEC_exact hamming (by decide +kernel)]

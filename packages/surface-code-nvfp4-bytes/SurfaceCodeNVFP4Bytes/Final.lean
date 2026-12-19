import SurfaceCodeNVFP4Bytes.Bytes
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! End-to-end: the shipped nibble streams, decoded, evaluate to the Lean networks for every rounding format. -/

theorem decode_eq (c : Code) (signs : Bool) (lit : List Nat) (layout : List (Nat × Nat)) (ms : List (List (List Int)))
    (hL : lowerL c signs = some ms) (hN : lowerNibbles c signs = decodeRows lit)
    (hE : entriesOK ms = true) (hR : rowsOK ms = true) (hS : shape ms = layout) :
    fromNibbles layout (decodeRows lit) = ms := by
  rw [← hN, ← hS]; unfold lowerNibbles; rw [hL]; exact fromNibbles_nibbles' ms hE hR

/-- 8-layer full-frame network: for every format, frame and sign list, output i of the decoded shipped bytes is `run8`. -/
theorem bytes_full (c : Code) (hF : Shallow.Fits c) (lit : List Nat) (layout : List (Nat × Nat)) (ms : List (List (List Int)))
    (hL : lowerL c false = some ms) (hOK : lowerOK c false = true) (hN : lowerNibbles c false = decodeRows lit)
    (hE : entriesOK ms = true) (hR : rowsOK ms = true) (hS : shape ms = layout)
    (f : Format) (e : Nat) (s : List Bool) (i : Nat) (hi : i < m c + c.rows.length) :
    (denseEval (fromNibbles layout (decodeRows lit)) (inputVec c false (source c e s)))[i]? = some (run8 c f e s i) := by
  rw [decode_eq c false lit layout ms hL hN hE hR hS, lowerL_sound c false ms hL hOK (source c e s) (by simp)]
  rw [List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.some.injEq, net, Bool.false_eq_true, ite_false, run8]
  exact (stable _ (fixes_two f) _ (compileShallowQEC_range c hF e s i)).symm

/-- 4-layer direct network (signs as given, `s.length = r` as in v0.5's `Direct`): output i is `run4`. -/
theorem bytes_direct (c : Code) (hF : Shallow.Fits c) (lit : List Nat) (layout : List (Nat × Nat)) (ms : List (List (List Int)))
    (hL : lowerL c true = some ms) (hOK : lowerOK c true = true) (hN : lowerNibbles c true = decodeRows lit)
    (hE : entriesOK ms = true) (hR : rowsOK ms = true) (hS : shape ms = layout)
    (f : Format) (s : List Bool) (hs : s.length = c.rows.length) (i : Nat) (hi : i < m c + c.rows.length) :
    (denseEval (fromNibbles layout (decodeRows lit)) (inputVec c true (bit s)))[i]? = some (run4 c f s i) := by
  have hx : true = true → ∀ j, c.rows.length ≤ j → bit s j = false := by
    intro _ j hj; simp [bit, List.getElem?_eq_none (by omega : s.length ≤ j)]
  rw [decode_eq c true lit layout ms hL hN hE hR hS, lowerL_sound c true ms hL hOK (bit s) hx]
  rw [List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.some.injEq, net, ite_true, run4]
  exact (stable _ (fixes_two f) _ (fourV c hF s hs i).ok).symm

end LowerL3

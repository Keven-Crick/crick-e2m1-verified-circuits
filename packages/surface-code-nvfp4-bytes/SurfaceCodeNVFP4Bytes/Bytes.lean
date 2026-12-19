import SurfaceCodeNVFP4Bytes.Sound8
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! Decoding the shipped nibble stream back to integer layer matrices (E2M1 codes via v0.5's `decode4`, halved:
the kit's doubled convention), and the lemma that it inverts `nibbles`. -/

def stride (cols : Nat) : Nat := ((cols + 31) / 32) * 32
def decRow (cols : Nat) (ns : List Nat) : List Int := (ns.take cols).map fun v => decode4 v / 2
def decLayer : Nat → Nat → List Nat → List (List Int) × List Nat
  | 0, _, ns => ([], ns)
  | r+1, cols, ns => ((decRow cols ns) :: (decLayer r cols (ns.drop (stride cols))).1, (decLayer r cols (ns.drop (stride cols))).2)
/-- layout: (rows, cols) per layer, as recorded in the shipped layout.json -/
def fromNibbles : List (Nat × Nat) → List Nat → List (List (List Int))
  | [], _ => []
  | (r, c)::L, ns => (decLayer r c ns).1 :: fromNibbles L (decLayer r c ns).2

def shape (ms : List (List (List Int))) : List (Nat × Nat) := ms.map fun a => (a.length, (a.headD []).length)
def entriesOK (ms : List (List (List Int))) : Bool := ms.all (·.all (·.all fun v => v == 1 || v == 0 || v == -1))
def rowsOK (ms : List (List (List Int))) : Bool := ms.all fun a => a.all fun row => row.length == (a.headD []).length

theorem dec_nib (v : Int) (h : (v == 1 || v == 0 || v == -1) = true) : decode4 (nib v) / 2 = v := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

theorem padRow (row : List Int) : (row.map nib ++ List.replicate (stride row.length - row.length) 0).length = stride row.length := by
  simp [stride]; omega

theorem decLayer_rows (cols : Nat) (rest : List Nat) : ∀ (a : List (List Int)),
    (∀ row ∈ a, row.length = cols) → (∀ row ∈ a, row.all (fun v => v == 1 || v == 0 || v == -1) = true) →
    decLayer a.length cols ((a.flatMap fun row => row.map nib ++ List.replicate (((row.length + 31) / 32) * 32 - row.length) 0) ++ rest) = (a, rest)
  | [], _, _ => by simp [decLayer]
  | row::a, hl, he => by
    have hr : row.length = cols := hl row List.mem_cons_self
    simp only [List.flatMap_cons, List.length_cons, decLayer, List.append_assoc]
    have hpad := padRow row
    have hdrop : List.drop (stride cols) ((row.map nib ++ List.replicate (((row.length + 31) / 32) * 32 - row.length) 0) ++
        ((a.flatMap fun row => row.map nib ++ List.replicate (((row.length + 31) / 32) * 32 - row.length) 0) ++ rest)) =
        ((a.flatMap fun row => row.map nib ++ List.replicate (((row.length + 31) / 32) * 32 - row.length) 0) ++ rest) := by
      rw [← hr]; unfold stride at hpad ⊢; rw [List.drop_append_of_le_length (by omega)]
      rw [List.drop_eq_nil_of_le (by omega)]; simp
    have htake : decRow cols ((row.map nib ++ List.replicate (((row.length + 31) / 32) * 32 - row.length) 0) ++
        ((a.flatMap fun row => row.map nib ++ List.replicate (((row.length + 31) / 32) * 32 - row.length) 0) ++ rest)) = row := by
      unfold decRow
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
      rw [List.map_map]
      conv => rhs; rw [← List.map_id row]
      apply List.map_congr_left; intro v hv
      exact dec_nib v (List.all_eq_true.mp (he row List.mem_cons_self) v hv)
    rw [List.append_assoc] at hdrop htake
    rw [htake, hdrop, decLayer_rows cols rest a (fun r hr' => hl r (List.mem_cons_of_mem _ hr')) (fun r hr' => he r (List.mem_cons_of_mem _ hr'))]

theorem fromNibbles_nibbles : ∀ (ms : List (List (List Int))) (rest : List Nat), entriesOK ms = true → rowsOK ms = true →
    fromNibbles (shape ms) (nibbles ms ++ rest) = ms
  | [], _, _, _ => by simp [shape, fromNibbles]
  | a::ms, rest, he, hr => by
    simp only [entriesOK, rowsOK, List.all_cons, Bool.and_eq_true] at he hr
    simp only [shape, List.map_cons, fromNibbles, nibbles, List.flatMap_cons, List.append_assoc]
    have hrows : ∀ row ∈ a, row.length = (a.headD []).length := fun row h => by simpa using List.all_eq_true.mp hr.1 row h
    have hent : ∀ row ∈ a, row.all (fun v => v == 1 || v == 0 || v == -1) = true := fun row h => List.all_eq_true.mp he.1 row h
    rw [decLayer_rows _ _ a hrows hent]
    simp only
    have := fromNibbles_nibbles ms rest he.2 hr.2
    simp only [shape, nibbles] at this
    rw [this]

theorem fromNibbles_nibbles' (ms : List (List (List Int))) (he : entriesOK ms = true) (hr : rowsOK ms = true) :
    fromNibbles (shape ms) (nibbles ms) = ms := by
  have := fromNibbles_nibbles ms [] he hr; simpa using this

end LowerL3

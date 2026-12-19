module
public import VerifiedCoprocessor.Brackets
public import VerifiedCoprocessor.Pauli
@[expose] public section
namespace VerifiedCoprocessor
set_option maxHeartbeats 1800000
variable {α : Type}

theorem frame_recovery (x z : Seq) (t : Nat) (m : Option Format) (ψ : Wave α)
    (h : Single (block x t,block z t)) :
    let p := (block x t,block z t)
    correction steane m x z t = p ∧ action (correction steane m x z t) (action p ψ) = ψ := by
  obtain ⟨hx,hz⟩ := single_parts _ h
  have a : correction steane m x z t = (block x t,block z t) :=
    Prod.ext ((steane_exact x z t false m).2.1.trans (one_error _ hx))
      ((steane_exact x z t true m).2.1.trans (one_error _ hz))
  exact ⟨a,by rw [a]; exact action_inverse _ _⟩

theorem transmit (x : Seven) : block (send x) 7 = x := rfl

theorem repair_word (y e : Seven) (h : check y = (false,false,false)) (g : weight e ≤ 1)
    (m : Option Format) :
    let x := send (add7 y e)
    syndrome (output steane m x x 7 false) = check e ∧
    sevenAt (output steane m x x 7 false) 28 = y := by
  let x := send (add7 y e)
  have p : check (block x 7) = check e := by
    change check (add7 y e) = _
    simp [check_add,h]
  refine ⟨(steane_exact x x 7 false m).1.trans p, (steane_exact x x 7 false m).2.2.trans ?_⟩
  change add7 (block x 7) (locate (check (block x 7))) = y
  rw [p,one_error _ g]
  change add7 (add7 y e) e = y
  simp [add7]

theorem direct_recovery (p : Frame) (h : Single p) (m : Option Format) (ψ : Wave α) :
    let x := readings p false
    let z := readings p true
    let q := correction measured m x z 3
    syndrome (output measured m x z 3 false) = check p.1 ∧
    syndrome (output measured m x z 3 true) = check p.2 ∧ q = p ∧ action q (action p ψ) = ψ := by
  let x := readings p false
  let z := readings p true
  have l : triple x 3 = check p.1 := row_syndrome p false
  have r : triple z 3 = check p.2 := row_syndrome p true
  obtain ⟨a,b⟩ := single_parts p h
  have u := measured_exact x z 3 false m
  have v := measured_exact x z 3 true m
  have e : correction measured m x z 3 = p := Prod.ext
    (u.2.trans ((congrArg locate l).trans (one_error _ a)))
    (v.2.trans ((congrArg locate r).trans (one_error _ b)))
  exact ⟨u.1.trans l,v.1.trans r,e,by rw [e]; exact action_inverse _ _⟩

theorem steane_logical (p : Frame) (h : Single p) (m : Option Format) (u v : Amp α) :
    let ψ := encode u v
    let q := correction measured m (readings p false) (readings p true) 3
    logical ψ ∧ (∀ b, ∀ g ∈ [g1,g2,g3],
      action (generator b g) (action p ψ) = signed (symp (generator b g) p) (action p ψ)) ∧
      q = p ∧ action q (action p ψ) = ψ :=
  ⟨(codewords u v).1,syndrome_sign p _ (codewords u v).1,
    (direct_recovery p h m (encode u v)).2.2⟩
end VerifiedCoprocessor

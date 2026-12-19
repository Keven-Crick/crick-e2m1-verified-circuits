module
public import VerifiedCoprocessor.Steane
@[expose] public section
namespace VerifiedCoprocessor
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
theorem check_as_dot (x : Seven) : check x = (dot7 g1 x,dot7 g2 x,dot7 g3 x) := by
  simp [check,dot7,g1,g2,g3]
theorem dot_comm (x y : Seven) : dot7 x y = dot7 y x := by simp [dot7,Bool.and_comm]
theorem dot_add (x y z : Seven) : dot7 x (add7 y z) = (dot7 x y ^^ dot7 x z) := by
  have a (i j k : Bool) : (i && (j ^^ k)) = ((i && j) ^^ (i && k)) := by
    cases i <;> simp
  have m (i j k l : Bool) : ((i ^^ j) ^^ (k ^^ l)) = ((i ^^ k) ^^ (j ^^ l)) := by
    simp [Bool.xor_left_comm]
  simp only [dot7,add7,a]
  conv =>
    lhs
    arg 1; arg 1; arg 1; arg 1; arg 1
    rw [m]
  conv =>
    lhs
    arg 1; arg 1; arg 1; arg 1
    rw [m]
  conv =>
    lhs
    arg 1; arg 1; arg 1
    rw [m]
  conv =>
    lhs
    arg 1; arg 1
    rw [m]
  conv =>
    lhs
    arg 1
    rw [m]
  rw [m]
@[simp] theorem dot_zero (x : Seven) : dot7 x zero7 = false := by simp [dot7,zero7]
@[simp] theorem zero_dot (x : Seven) : dot7 zero7 x = false := by rw [dot_comm,dot_zero]
@[simp] theorem add_zero (x : Seven) : add7 zero7 x = x := by simp [add7,zero7]
@[simp] theorem add_self (x y : Seven) : add7 x (add7 x y) = y := by simp [add7]
theorem add_swap (x y z : Seven) : add7 x (add7 y z) = add7 y (add7 x z) := by
  simp [add7,Bool.xor_left_comm]
theorem check_add (x y : Seven) :
    check (add7 x y) = ((check x).1 ^^ (check y).1, (check x).2.1 ^^ (check y).2.1,
      (check x).2.2 ^^ (check y).2.2) := by simp only [check_as_dot,dot_add]
theorem row_syndrome (p : Frame) (b : Bool) :
    (symp (generator b g1) p,symp (generator b g2) p,symp (generator b g3) p) =
      check (if b then p.2 else p.1) := by
  cases b <;> simp [symp,generator,check_as_dot]

theorem one_error (x : Seven) (h : weight x ≤ 1) : locate (check x) = x := by
  have u : ∀ a b c d e f g : Bool, weight ⟨a,b,c,d,e,f,g⟩ ≤ 1 →
      locate (check ⟨a,b,c,d,e,f,g⟩) = ⟨a,b,c,d,e,f,g⟩ := by decide
  cases x; exact u _ _ _ _ _ _ _ h

theorem single_parts (p : Frame) (h : Single p) : weight p.1 ≤ 1 ∧ weight p.2 ≤ 1 := by
  have m (x y : Bool) : x.toNat ≤ (x || y).toNat ∧ y.toNat ≤ (x || y).toNat := by
    cases x <;> cases y <;> decide
  have a := m p.1.a p.2.a
  have b := m p.1.b p.2.b
  have c := m p.1.c p.2.c
  have d := m p.1.d p.2.d
  have e := m p.1.e p.2.e
  have f := m p.1.f p.2.f
  have g := m p.1.g p.2.g
  unfold Single weight at h; unfold weight; dsimp only at h; omega

variable {α : Type}
theorem rot0 (x : Amp α) : rotate false false x = x := by
  cases x with
  | none => rfl
  | some p => simp [rotate]
theorem rot2 (a s : Bool) (x : Amp α) : rotate a s (rotate a (a ^^ s) x) = x := by
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨u,v,y⟩ := p
    cases a <;> cases s <;> cases u <;> cases v <;> rfl
theorem action_inverse (p : Frame) (ψ : Wave α) : action p (action p ψ) = ψ := by
  funext b
  simp only [action,add_self,dot_add,dot_comm p.2 p.1]
  have t := rot2 (dot7 p.1 p.2) (dot7 p.1 p.2 ^^ dot7 p.2 b) (ψ b)
  simpa using t

theorem rotate_swap (a b c d u v : Bool) (x : Amp α) :
    rotate a b (rotate c (d ^^ u) x) =
      rotate false (u ^^ v) (rotate c d (rotate a (b ^^ v) x)) := by
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨e,f,y⟩ := p
    cases a <;> cases c <;> cases e <;> simp [rotate,Bool.xor_left_comm,Bool.xor_comm]

theorem commutation (p q : Frame) (ψ : Wave α) :
    action p (action q ψ) = signed (symp p q) (action q (action p ψ)) := by
  funext b
  unfold signed action symp
  rw [add_swap q.1 p.1 b]
  simp only [dot_add,dot_comm q.2 p.1]
  have t := rotate_swap (dot7 p.1 p.2) (dot7 p.2 p.1 ^^ dot7 p.2 b)
    (dot7 q.1 q.2) (dot7 q.2 q.1 ^^ dot7 q.2 b) (dot7 p.1 q.2) (dot7 p.2 q.1)
    (ψ (add7 p.1 (add7 q.1 b)))
  simpa only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm] using t

theorem syndrome_sign (p : Frame) (ψ : Wave α) (h : logical ψ) (b : Bool) (g : Seven)
    (hg : g ∈ [g1,g2,g3]) :
    action (generator b g) (action p ψ) = signed (symp (generator b g) p) (action p ψ) := by
  rw [commutation,h b g hg]

theorem codewords (u v : Amp α) :
    logical (encode u v) ∧ encode u v zero7 = u ∧ encode u v ones7 = v := by
  refine ⟨?_,by simp [encode,show check zero7 = (false,false,false) by decide],
    by rw [encode,ite_eq_left (by decide),ite_eq_left (by decide)]⟩
  intro b g hg
  have ortho : check g = (false,false,false) ∧ dot7 ones7 g = false := by
    simp at hg
    rcases hg with rfl|rfl|rfl <;> decide
  funext y
  cases b
  · have a : check y = (false,false,false) → dot7 g y = false := by
      rw [check_as_dot]; simp at hg; simp
      grind
    change rotate (dot7 zero7 g) (dot7 g (add7 zero7 y)) (encode u v (add7 zero7 y)) = _
    rw [zero_dot,add_zero]
    by_cases hy : check y = (false,false,false)
    · rw [a hy,rot0]
    simp [encode,hy,rotate]
  · change rotate (dot7 g zero7) (dot7 zero7 (add7 g y)) (encode u v (add7 g y)) = _
    rw [dot_zero,zero_dot,rot0]
    simp [encode,check_add,ortho.1,dot_add,ortho.2]
    generalize check y = s; obtain ⟨i,j,k⟩ := s; simp
end VerifiedCoprocessor

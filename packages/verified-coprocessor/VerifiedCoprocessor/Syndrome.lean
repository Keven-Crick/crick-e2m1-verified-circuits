module
public import VerifiedCoprocessor.Precision
@[expose] public section
namespace VerifiedCoprocessor
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
theorem arith_ok (m : Option Format) : Fixes (arith m) 2 := by
  cases m with
  | none => exact fun _ _ => rfl
  | some f => exact fixes_two f
theorem append_eval (p q : CoreRASP) (a : Bank) :
    eval (p++q) a = eval q (eval p a) := List.foldl_append
theorem lag_step (x : Seq) (i : Nat) :
    last (fun _ => true) (lag x i) = lag x (i+1) := by
  funext t
  cases t with
  | zero => simp [lag,last]
  | succ t =>
    rw [last,ite_eq_left rfl]
    unfold lag
    split <;> split
    · congr 1; omega
    · omega
    · omega
    · rfl
theorem lag_zero (x : Seq) : last (fun _ => true) x = lag x 0 := by
  funext t; cases t <;> simp [last,lag]
theorem shifted (i : Nat) (x : Seq) (a : Bank)
    (o : a 1 = fun _ => true) (u : a 3 = lag x 0) :
    (∀ j, j ≠ 3 → eval (shifts i) a j = a j) ∧ eval (shifts i) a 3 = lag x i := by
  induction i with
  | zero => exact ⟨fun _ _ => rfl,u⟩
  | succ i ih =>
    have e : shifts (i+1) = shifts i ++ [⟨.prev,3,1,3⟩] := by
      unfold shifts; rw [List.replicate_succ']
    simp only [e,append_eval]
    constructor
    · intro j hj
      change step (eval (shifts i) a) _ _ = _
      rw [step,ite_eq_right hj,ih.1 j hj]
    · change last (eval (shifts i) a 1) (eval (shifts i) a 3) = _
      rw [ih.1 1 (by decide),o,ih.2,lag_step]

theorem accumulated (l : List Nat) (a : Bank) (o : a 1 = fun _ => true) (t : Nat) :
    eval (l.flatMap term) a 2 t = (a 2 t ^^ parity l (a 0) t) := by
  induction l generalizing a with
  | nil => simp [eval,parity]
  | cons i l ih =>
    let b := step a ⟨.prev,3,1,0⟩
    obtain ⟨pass,v⟩ := shifted i (a 0) b o (by change last (a 1) (a 0) = _; rw [o,lag_zero])
    have p (j : Nat) (h : j ≠ 3) : eval (shifts i) b j = a j := by
      rw [pass j h]; simp [b,step,h]
    let u := step (eval (shifts i) b) ⟨.xor,2,2,3⟩
    have s : u 0 = a 0 := p 0 (by decide)
    have g : u 1 = a 1 := p 1 (by decide)
    have r : u 2 t = (a 2 t ^^ lag (a 0) i t) := by
      change (eval (shifts i) b 2 t ^^ eval (shifts i) b 3 t) = _
      rw [p 2 (by decide),v]
    rw [List.flatMap_cons,append_eval,term,append_eval,append_eval]
    change eval (l.flatMap term) u 2 t = _
    rw [ih u (g.trans o),s,r]
    simp [parity]

theorem syndrome_verifier (l : List Nat) (x : Seq) (t : Nat) (m : Option Format) :
    run (arith m) (compile (clause l)) (mono x) 2 t = bv (parity l x t) := by
  rw [fixed_run _ _ _ (arith_ok m),clause,append_eval,accumulated _ _ rfl]
  change bv ((x t ^^ x t) ^^ parity l x t) = _
  simp
end VerifiedCoprocessor

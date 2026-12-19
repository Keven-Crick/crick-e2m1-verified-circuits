module
public import VerifiedRASP.Defs
@[expose] public section
namespace VerifiedRASP
theorem precision {p : Nat} (r : Int → Int) (h : Rounds (p+1) r) : Fixes r (2^(p+1)) := by
  intro x hx
  apply h x hx
  by_cases g : x.natAbs < 2^(p+1)
  · exact ⟨x,0,g,by simp⟩
  unfold Fits
  rw [Nat.pow_succ] at hx g ⊢
  have pos : 0 < 2^p := Nat.pow_pos (by decide)
  by_cases t : x ≥ 0
  · exact ⟨↑(2^p : Nat),1,by omega,by rw [Int.pow_one]; omega⟩
  exact ⟨-↑(2^p : Nat),1,by omega,by rw [Int.pow_one]; omega⟩
theorem executable {A : Type} (m : Machine A) (b : Nat) (h : m.exact b) (e : E) (u : e.peak ≤ b) :
    e.execute m = m.encode (e.ev id) := by
  induction e with
  | lit x | wt x => rfl
  | relu x ih =>
    have t : x.peak ≤ b := (Nat.max_le.mp u).2
    have a := (Nat.max_le.mp t).1
    rw [E.execute, ih t]
    exact (h _ _ a a).2.2.1
  | add x y ih jh | mul x y ih jh =>
    have g : x.peak ≤ b ∧ y.peak ≤ b := Nat.max_le.mp (Nat.max_le.mp u).2
    have t := h _ _ (Nat.max_le.mp g.1).1 (Nat.max_le.mp g.2).1
    rw [E.execute,ih g.1,jh g.2]
    first | exact t.1 (Nat.max_le.mp u).1 | exact t.2.1 (Nat.max_le.mp u).1
  | win a c x y ah ch ih jh =>
    have g : (a.peak ≤ b ∧ c.peak ≤ b) ∧ (x.peak ≤ b ∧ y.peak ≤ b) := by
      simpa only [E.peak,E.subPeak,Nat.max_le] using (Nat.max_le.mp u).2
    have t := h _ _ (Nat.max_le.mp g.1.1).1 (Nat.max_le.mp g.1.2).1
    simp only [E.execute,ah g.1.1,ch g.1.2,ih g.2.1,jh g.2.2,E.ev,t.2.2.2]
    split <;> rfl
variable {n : Nat} {x y : Input n} {L : Nat}
theorem lastCausal (h : ∀ t, t < L → x t = y t) (k v : Fin n) (s : Nat) (hs : s ≤ L) :
    last x k v s = last y k v s := by
  induction s with
  | zero => rfl
  | succ t ih => rw [last,last,h t hs,ih (by omega)]
theorem causal (p : CoreRASP n) (h : ∀ t, t < L → x t = y t) :
    ∀ t, t < L → eval p x t = eval p y t := by
  induction p generalizing x y with
  | nil => exact h
  | cons i p ih =>
    apply ih (x:=step x i) (y:=step y i)
    intro t ht
    funext j
    cases i with
    | set => simp only [step,h t ht]
    | select_last_where d k v => simp only [step,h t ht,lastCausal h k v t (by omega)]
end VerifiedRASP

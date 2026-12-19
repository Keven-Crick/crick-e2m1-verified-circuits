module
public import VerifiedRASP.Word
@[expose] public section
namespace VerifiedRASP
variable (a : Sig (Fin 3))
theorem ternaryMag : magnitude 1 (ternary a) := by
  intro t i; unfold ternary; split <;> decide
theorem lastThreshold (i : Fin 5) (hi : i.val < 2) (t : Nat) :
    last (ternary a) i i t = if i.val < maximum a t then 1 else 0 := by
  induction t with
  | zero => simp [maximum,last]
  | succ t ih =>
    rw [last,ih,maximum]
    simp [ternary,hi]; split <;> try split <;> try split <;> omega
theorem maxBound (t : Nat) : maximum a t ≤ 2 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => rw [maximum]; have := (a t).isLt; omega
theorem maxRow (t : Nat) : eval runningMax (ternary a) t 4 = ↑(maximum a (t+1)) := by
  let x := ternary a
  let y := step x (.select_last_where 2 0 0)
  let z := step y (.select_last_where 3 1 1)
  have p : z t 2 = if 0 < maximum a t then 1 else 0 := by
    change x t 2 + last x 0 0 t = _
    have h : x t 2 = 0 := by simp +decide [x,ternary]
    rw [h,Int.zero_add]; exact lastThreshold a 0 (by decide) t
  have pv (j : Nat) : last y 1 1 j = last x 1 1 j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [last,last,ih]; rfl
  have q : z t 3 = if 1 < maximum a t then 1 else 0 := by
    change x t 3 + last y 1 1 t = _
    have h : x t 3 = 0 := by simp +decide [x,ternary]
    rw [h,Int.zero_add,pv]; exact lastThreshold a 1 (by decide) t
  have r : z t 0 = if 0 < (a t).val then 1 else 0 := by
    change x t 0 = _; simp [x,ternary]
  have s : z t 1 = if 1 < (a t).val then 1 else 0 := by
    change x t 1 = _; simp [x,ternary]
  change 1 * bit (1*z t 0 + 1*z t 2 + 0) + 1 * bit (1*z t 1 + 1*z t 3 + 0) + 0 = _
  rw [p,q,r,s,maximum]
  have := maxBound a t
  have h := (a t).isLt
  unfold bit; grind
theorem monoFix {r : Int → Int} {u v : Nat} (h : Fixes r v) (e : u ≤ v) : Fixes r u :=
  fun _ g => h _ (Nat.le_trans g e)
theorem arithmeticOK (r : Int → Int) (h : Fixes r 80) (a b : Bits) (s : Bool) :
    run r (compile (arithmetic s)) (pairIn a b) = eval (arithmetic s) (pairIn a b) :=
  safeEval _ (m:=1) (by decide) _ (pairMag a b) _ (monoFix h (by cases s <;> decide))
theorem compareOK (r : Int → Int) (h : Fixes r 80) (a b : Bits) :
    run r (compile compareBits) (pairIn a b) = eval compareBits (pairIn a b) :=
  safeEval _ (m:=1) (by decide) _ (pairMag a b) _ (monoFix h (by decide))
theorem maxOK (r : Int → Int) (h : Fixes r 80) :
    run r (compile runningMax) (ternary a) = eval runningMax (ternary a) :=
  safeEval _ (m:=1) (by decide) _ (ternaryMag a) _ (monoFix h (by decide))
end VerifiedRASP

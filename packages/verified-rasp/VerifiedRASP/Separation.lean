module
public import VerifiedRASP.Defs
@[expose] public section
namespace VerifiedRASP
theorem noProduct (w o : Int) (hw : E2M1 w) (ho : E2M1 o) : o*w ≠ 20 := by
  intro e
  have h := congrArg Int.natAbs e
  rw [Int.natAbs_mul] at h
  simp [E2M1] at hw ho
  rcases hw with e|e|e|e|e|e|e|e <;> rcases ho with g|g|g|g|g|g|g|g <;> simp [e,g] at h
theorem missFive (w b o c : Int) (hw : E2M1 w) (ho : E2M1 o) :
    ¬ (residual w b o c 0 = 0 ∧ residual w b o c 1 = 24 ∧ residual w b o c 2 = 48) := by
  rintro ⟨p,q,t⟩
  simp only [residual,Int.mul_zero,Int.mul_one,Int.zero_add,rel] at p q t
  apply noProduct w o hw ho
  by_cases h : w+b ≤ 0
  · rw [Int.max_eq_right h,Int.mul_zero] at q
    by_cases a : b ≤ 0
    · rw [Int.max_eq_right a,Int.mul_zero] at p; omega
    rw [Int.max_eq_right (show w*2+b ≤ 0 by omega),Int.mul_zero] at t; omega
  rw [Int.max_eq_left (by omega : 0 ≤ w+b),Int.mul_add] at q
  by_cases a : 0 ≤ b
  · rw [Int.max_eq_left a] at p; omega
  rw [Int.max_eq_left (by omega : 0 ≤ w*2+b),Int.mul_add,← Int.mul_assoc] at t
  omega
theorem wideFive (x : Int) :
    4*(x+5*rel x) = residual 2 0 8 0 x + 2*rel (2*x) := by
  unfold residual rel; omega
end VerifiedRASP

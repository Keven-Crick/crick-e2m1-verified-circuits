module
public import VerifiedRASP.Defs
@[expose] public section
namespace VerifiedRASP
theorem code_ok (x : Int) (hx : E2M1 x) : encode4 x < 16 ∧ decode4 (encode4 x) = x := by
  simp [E2M1] at hx
  have : x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 ∨ x = 3 ∨ x = -3 ∨ x = 4 ∨ x = -4 ∨
      x = 6 ∨ x = -6 ∨ x = 8 ∨ x = -8 ∨ x = 12 ∨ x = -12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem nearest_below (f a : Nat) (h : a ≤ 2^(f+1)) : nearestMag f a = a := by
  by_cases t : a = 2^(f+1)
  · subst a
    rw [nearestMag, Nat.log2_two_pow,show f + 1 - f = 1 by omega,Nat.pow_one,Nat.pow_succ]
    unfold roundedDiv
    dsimp
    split <;> omega
  have s : a.log2 - f = 0 := by
    by_cases z : a = 0
    · simp [z]
    have : a.log2 < f + 1 := (Nat.log2_lt z).mpr (by omega)
    omega
  rw [nearestMag,s,Nat.pow_zero]
  unfold roundedDiv
  dsimp
  split <;> omega
theorem nearest_exact (f : Nat) : Fixes (nearest f) (2^(f+1)) := by
  intro x hx
  simp only [nearest,nearest_below f _ hx]
  split <;> omega
end VerifiedRASP

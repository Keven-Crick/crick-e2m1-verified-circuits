module
public import VerifiedRASP.Defs
@[expose] public section
namespace VerifiedRASP
set_option maxHeartbeats 800000
variable {n : Nat}
def Valid (w : Int) := E2M1 w ∧ w % 2 = 0
theorem wfLayer (i : Instr n) (l : Layer n) (h : l ∈ emit i) (w : Int) (hw : w ∈ l.codes) :
    Valid w := by
  have s (a : Sign) : a.z.natAbs ≤ 1 := by cases a <;> decide
  have bound : w ∈ ([-4,-2,0,2,4] : List Int) := by
    cases i with
    | set d m f =>
      simp [emit] at h; subst l
      have a := s f.a
      have b := s f.b
      have c := s f.bias
      cases m <;> simp [write,eraseUnits,row,Layer.codes,Aff.codes,lower,change] at hw ⊢ <;> omega
    | select_last_where d k v =>
      simp [emit] at h
      rcases h with rfl|rfl <;> simp [write,eraseUnits,row,Layer.codes,Aff.codes] at hw ⊢ <;> omega
  simp at bound
  rcases bound with rfl|rfl|rfl|rfl|rfl <;> unfold Valid E2M1 <;> decide
theorem wf (p : CoreRASP n) (w : Int) (h : w ∈ codes (compile p)) : Valid w := by
  obtain ⟨l,hl,u⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,t⟩ := List.mem_flatMap.mp hl
  exact wfLayer i l t w u
theorem stable (r : Int → Int) (b : Nat) (fix : Fixes r b) (e : E) (h : e.peak ≤ b) :
    e.ev r = e.ev id := by
  have top := fix _ (Nat.max_le.mp h).1
  have sub := (Nat.max_le.mp h).2
  induction e with
  | lit x => exact top
  | wt w => exact top
  | relu x ih =>
    have g : x.peak ≤ b := sub
    rw [E.ev,ih g (fix _ (Nat.max_le.mp g).1) (Nat.max_le.mp g).2]
    exact top
  | add x y ih jh | mul x y ih jh =>
    have g : x.peak ≤ b ∧ y.peak ≤ b := Nat.max_le.mp sub
    rw [E.ev,ih g.1 (fix _ (Nat.max_le.mp g.1).1) (Nat.max_le.mp g.1).2,
      jh g.2 (fix _ (Nat.max_le.mp g.2).1) (Nat.max_le.mp g.2).2]
    exact top
  | win a c x y ah ch ih jh =>
    have g : (a.peak ≤ b ∧ c.peak ≤ b) ∧ (x.peak ≤ b ∧ y.peak ≤ b) := by
      simpa only [E.subPeak,E.peak,Nat.max_le] using sub
    rw [E.ev,ah g.1.1 (fix _ (Nat.max_le.mp g.1.1).1) (Nat.max_le.mp g.1.1).2,
      ch g.1.2 (fix _ (Nat.max_le.mp g.1.2).1) (Nat.max_le.mp g.1.2).2,
      ih g.2.1 (fix _ (Nat.max_le.mp g.2.1).1) (Nat.max_le.mp g.2.1).2,
      jh g.2.2 (fix _ (Nat.max_le.mp g.2.2).1) (Nat.max_le.mp g.2.2).2]
    rfl
end VerifiedRASP

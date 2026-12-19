module
public import VerifiedRASP.Defs
public import VerifiedRASP.Word
@[expose] public section
namespace VerifiedRASP
set_option maxHeartbeats 1000000
variable (a b : Bits)
def hq : Aff 1 := ⟨4,none,-4,some 0,-2⟩
def hv : Aff 1 := ⟨0,none,0,none,4⟩
def hk : Aff 1 := ⟨4,some 0,-4,none,-2⟩
def ho : Aff 1 := ⟨-2,some 0,0,none,4⟩
def enhanced := applyLayer (port a b) boost
theorem choose (a b x y : E) :
    val (.win a b x y) = if val a ≥ val b then val x else val y := rfl
theorem prodV (x y : E) : val (.mul x y) = val x * val y := rfl
theorem amp (q : E) (t : Nat) :
    let z := tournament (port a b) q (query 1) hv t
    val z.1 = (if t = 0 then 0 else max (val q) 0) ∧
    val z.2 = (if t ≠ 0 ∧ val q ≥ 0 then 2 else 0) := by
  induction t with
  | zero => simp [tournament,val,E.ev]
  | succ t ih =>
    have h : val (hv.dot (port a b t)) = 2 := by change dotV _ _ = _; rw [vd]; simp [hv]
    dsimp only at ih
    simp only [tournament,choose,prodV,qOne,Int.mul_one,h,ih.1,ih.2]
    split <;> split <;> first | omega | (split <;> omega)
theorem first (t : Nat) :
    val (enhanced a b t none) = bval (a t) ∧
    val (enhanced a b t (some 0)) = bval (b t) +
      (if t ≠ 0 ∧ a t = true ∧ b t = false then 2 else 0) := by
  refine ⟨rfl,?_⟩
  change bval (b t) + 1 * val (tournament (port a b) (hq.dot (port a b t)) (query 1) hv t).2 = _
  have e : val (hq.dot (port a b t)) = 2*bval (a t) - 2*bval (b t) - 1 := by
    change dotV _ _ = _; rw [vd]
    change 2*bval (a t)+(-2)*bval (b t)+(-1) = _; omega
  rw [(amp a b _ t).2,e]
  cases a t <;> cases b t <;> simp [bval]
def second (s : Nat) := tournament (enhanced a b) ((query 1).dot (enhanced a b s)) hk ho s
theorem readout (q : E) (one : val q = 1) (s : Nat) :
    let z := tournament (enhanced a b) q hk ho s
    (val z.1 = 0 ∨ val z.1 = 1) ∧ val z.2 = bval (carry true a b s) := by
  induction s with
  | zero => exact ⟨.inl rfl,rfl⟩
  | succ s ih =>
    obtain ⟨u,v⟩ := first a b s
    have k : val (hk.dot (enhanced a b s)) =
        2 * val (enhanced a b s (some 0)) - 2 * val (enhanced a b s none) - 1 := by
      change dotV _ _ = _; rw [vd]; simp [hk]; omega
    have o : val (ho.dot (enhanced a b s)) = 2 - val (enhanced a b s (some 0)) := by
      change dotV _ _ = _; rw [vd]; simp [ho]; omega
    dsimp only at ih
    simp only [tournament,choose,prodV,one,Int.one_mul,k,o,v,u,ih.2,carry]
    by_cases e : s=0
    · subst s
      cases a 0 <;> cases b 0 <;> simp [bval,carry,tournament,val,E.ev,reset,unequal]
    cases a s <;> cases b s <;> simp [e,bval,reset,unequal] at ih ⊢ <;>
      split <;> first | omega | (split <;> omega)
theorem tinyCorrect (L : Nat) (e : a L = false) :
    tiny a b L = if unsigned a L < unsigned b L then 1 else 0 := by
  change val (enhanced a b L none) + 1 * val (second a b L).2 = _
  unfold second
  rw [(first a b L).1,e,(readout a b _ (qOne _) L).2,(compareMath a b L).1]
  simp [bval]
theorem tinyWF : ∀ w ∈ codes [boost,readLT], Valid w := by
  simp [codes,Layer.codes,Aff.codes,boost,readLT,Valid,E2M1]
end VerifiedRASP

module
public import VerifiedRASP.Defs
public import VerifiedRASP.Cert
@[expose] public section
namespace VerifiedRASP
set_option maxHeartbeats 1800000
variable (a b : Bits)
def unequal (a b : Bool) := a ^^ b
def reset (sub a b : Bool) := if sub then unequal a b else !(unequal a b)
def carry (sub : Bool) (a b : Bits) : Nat → Bool
  | 0 => false
  | t+1 => if reset sub (a t) (b t) then b t else carry sub a b t
def mismatch (a b : Bits) : Nat → Bool
  | 0 => false
  | t+1 => if unequal (a t) (b t) then true else mismatch a b t
theorem pairMag : magnitude 1 (pairIn a b) := by
  intro t j
  unfold pairIn bval
  split <;> repeat' first | split | decide
theorem bv01 (x : Bool) : bval x = 0 ∨ bval x = 1 := by cases x <;> decide
theorem features (t : Nat) : let y := eval diff (pairIn a b)
    y t 1 = bval (b t) ∧ y t 4 = bval (unequal (a t) (b t)) ∧
    y t 5 = bval (!(unequal (a t) (b t))) ∧ y t 6 = 0 ∧ y t 7 = 0 := by
  simp +decide [eval,diff,step,Mode.act,Form.atRow,Sign.z,pairIn]
  all_goals first | rfl | (cases a t <;> cases b t <;> decide)
theorem prev (sub : Bool) (t : Nat) :
    last (eval diff (pairIn a b)) (if sub then 4 else 5) 1 t = bval (carry sub a b t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨p,q,r,_,_⟩ := features a b t
    rw [last,carry,ih,p]
    cases sub <;> simp only [Bool.false_eq_true,↓reduceIte,q,r,reset] <;>
      cases unequal (a t) (b t) <;> simp [bval]
theorem miss (t : Nat) :
    last (eval diff (pairIn a b)) 4 4 t = bval (mismatch a b t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [last,mismatch,ih,(features a b t).2.1]
    cases unequal (a t) (b t) <;> simp [bval]
theorem arithRow (sub : Bool) (t : Nat) :
    let y := eval (arithmetic sub) (pairIn a b)
    y t 6 = bval (carry sub a b t) ∧ y t 7 = bval (unequal (unequal (a t) (b t)) (carry sub a b t)) := by
  let x := eval diff (pairIn a b)
  have p : x t 6 = 0 := (features a b t).2.2.2.1
  have q : x t 4 = bval (unequal (a t) (b t)) := (features a b t).2.1
  have r : last x (if sub then 4 else 5) 1 t = bval (carry sub a b t) := prev a b sub t
  simp only [arithmetic,eval,List.foldl_append]
  change (let y := List.foldl step x ([.select_last_where 6 (if sub then 4 else 5) 1,
    .set 2 .clip ⟨.pos,4,.neg,6,.off⟩,.set 3 .clip ⟨.pos,6,.neg,4,.off⟩,.set 7 .clip ⟨.pos,2,.pos,3,.off⟩] : CoreRASP 8)
          y t 6 = _ ∧ y t 7 = _)
  simp +decide [step,Mode.act,Form.atRow,Sign.z,p,q,r]
  all_goals cases unequal (a t) (b t) <;> cases carry sub a b t <;> decide
theorem lastMap (x y : Input 8) (h : ∀ t, x t 4 = y t 4) (t : Nat) : last x 4 4 t = last y 4 4 t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [last,last,h,ih]
theorem compRow (t : Nat) :
    let y := eval compareBits (pairIn a b)
    y t 6 = bval (carry true a b t) ∧ y t 7 = bval (!(mismatch a b t)) := by
  let x := eval diff (pairIn a b)
  let y := step x (.select_last_where 6 4 1)
  have p : y t 6 = bval (carry true a b t) := by
    have e : last x 4 1 t = bval (carry true a b t) := prev a b true t
    have q : x t 6 = 0 := (features a b t).2.2.2.1
    simp [y,step,q,e]
  have v : y t 7 = 0 := (features a b t).2.2.2.2
  have m : last y 4 4 t = bval (mismatch a b t) :=
    (lastMap y x (fun _ => rfl) t).trans (miss a b t)
  simp only [compareBits,eval,List.foldl_append]
  change let z := step (step y (.select_last_where 7 4 4)) (.set 7 .clip ⟨.neg,7,.off,7,.pos⟩)
         z t 6 = _ ∧ z t 7 = _
  simp +decide [step,Mode.act,Form.atRow,Sign.z,p,v,m]
  all_goals cases mismatch a b t <;> decide
theorem unsignedBound (x : Bits) (t : Nat) : 0 ≤ unsigned x t ∧ unsigned x t < 2^t := by
  unfold unsigned
  induction t with
  | zero => simp [number]
  | succ t ih =>
    rw [number,Int.pow_succ]
    have := bv01 (x t)
    rcases this with h|h <;> rw [h] <;> omega
theorem compareMath (t : Nat) :
    bval (carry true a b t) = (if unsigned a t < unsigned b t then 1 else 0) ∧
    bval (!(mismatch a b t)) = (if unsigned a t = unsigned b t then 1 else 0) := by
  induction t with
  | zero => simp [unsigned,number,carry,mismatch,bval]
  | succ t ih =>
    have u := unsignedBound a t
    have v := unsignedBound b t
    have f (x : Bits) : unsigned x (t+1) = unsigned x t + 2^t*bval (x t) := rfl
    rw [carry,mismatch,f,f]
    cases a t <;> cases b t <;> simp [reset,unequal,bval] at ih ⊢ <;> first | omega | assumption | grind
theorem ripple (sub u v c : Bool) :
    let r := bval (if reset sub u v then v else c)
    let s := bval (unequal (unequal u v) c)
    if sub then bval u - bval v - bval c = s - 2*r
    else bval u + bval v + bval c = s + 2*r := by
  cases sub <;> cases u <;> cases v <;> cases c <;> decide
theorem binary (sub : Bool) : BinaryOut (eval (arithmetic sub) (pairIn a b)) := by
  intro t
  obtain ⟨c,d⟩ := arithRow a b sub t
  rw [c,d]
  exact ⟨bv01 _,bv01 _⟩
theorem addMath (t : Nat) : let x := eval (arithmetic false) (pairIn a b)
    unsigned a t + unsigned b t = digits x t + 2^t*x t 6 := by
  let x := eval (arithmetic false) (pairIn a b)
  change unsigned a t + unsigned b t = digits x t + 2^t*x t 6
  induction t with
  | zero =>
    have h : x 0 6 = 0 := (arithRow a b false 0).1
    rw [h]; rfl
  | succ t ih =>
    have h : bval (a t) + bval (b t) + x t 6 = x t 7 + 2 * x (t+1) 6 := by
      unfold x
      rw [(arithRow a b false t).1,(arithRow a b false t).2,(arithRow a b false (t+1)).1,carry]
      exact ripple false _ _ _
    have q := congrArg (fun j => (2:Int)^t * j) h
    simp only [Int.mul_add,← Int.mul_assoc] at q
    unfold unsigned digits at ih ⊢
    rw [number,number,number,Int.pow_succ]; omega
theorem subMath (t : Nat) : let x := eval (arithmetic true) (pairIn a b)
    unsigned a t - unsigned b t = digits x t - 2^t*x t 6 := by
  let x := eval (arithmetic true) (pairIn a b)
  change unsigned a t - unsigned b t = digits x t - 2^t*x t 6
  induction t with
  | zero =>
    have h : x 0 6 = 0 := (arithRow a b true 0).1
    rw [h]; rfl
  | succ t ih =>
    have h : bval (a t) - bval (b t) - x t 6 = x t 7 - 2 * x (t+1) 6 := by
      unfold x
      rw [(arithRow a b true t).1,(arithRow a b true t).2,(arithRow a b true (t+1)).1,carry]
      exact ripple true _ _ _
    have q := congrArg (fun j => (2:Int)^t * j) h
    simp only [Int.mul_sub,← Int.mul_assoc] at q
    unfold unsigned digits at ih ⊢
    rw [number,number,number,Int.pow_succ]; omega
end VerifiedRASP

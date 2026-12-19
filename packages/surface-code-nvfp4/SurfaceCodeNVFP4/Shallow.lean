module
public import SurfaceCodeNVFP4.Codes
@[expose] public section
namespace SurfaceCodeNVFP4.Shallow
set_option maxHeartbeats 1500000

-- In an open term, lit i names input i. After binding it is a binary value.
-- All constants, including the bias, use the existing doubled E2M1 convention.
def bindInput (x : Seq) : E → E
  | .lit i => .lit (bv (x i.toNat))
  | .wt w => .wt w
  | .add a b => .add (bindInput x a) (bindInput x b)
  | .mul a b => .mul (bindInput x a) (bindInput x b)
  | .relu a => .relu (bindInput x a)
  | .win a b c d => .win (bindInput x a) (bindInput x b) (bindInput x c) (bindInput x d)

def depth : E → Nat
  | .lit _ | .wt _ => 0
  | .add a b | .mul a b => max (depth a) (depth b)
  | .relu a => depth a + 1
  | .win _ _ _ _ => 99

def Ternary : E → Prop
  | .lit i => 0 ≤ i
  | .wt w => w = -2 ∨ w = 0 ∨ w = 2
  | .add a b => Ternary a ∧ Ternary b
  | .mul a b => a = .wt (-2) ∧ Ternary b
  | .relu a => Ternary a
  | .win _ _ _ _ => False

structure V (x : Seq) (d : Nat) (a : E) (z : Int) : Prop where
  wf : Ternary a
  ht : depth a ≤ d
  ok : Safe (bindInput x a)
  eq : (bindInput x a).ev id = z

variable {x : Seq} {d : Nat} {a b : E} {u v : Int}

theorem addV (ha : V x d a u) (hb : V x d b v) (h : (u+v).natAbs ≤ 2) :
    V x d (.add a b) (u+v) := by
  exact ⟨⟨ha.wf,hb.wf⟩,by rw [depth]; exact Nat.max_le.mpr ⟨ha.ht,hb.ht⟩,
    ⟨ha.ok,hb.ok,by rw [ha.eq,hb.eq]; exact h⟩,by simp [bindInput,E.ev,ha.eq,hb.eq]⟩

def neg (a : E) := E.mul (.wt (-2)) a
theorem negV (ha : V x d a u) (h : u.natAbs ≤ 2) : V x d (neg a) (-u) := by
  refine ⟨⟨rfl,ha.wf⟩,by simp [neg,depth,ha.ht],?_,?_⟩
  · exact ⟨by simp [bindInput,Safe],ha.ok,by simp [bindInput,E.ev,ha.eq,h]⟩
  · simp [neg,bindInput,E.ev,ha.eq]

theorem rectV (ha : V x d a u) (h : (rel u).natAbs ≤ 2) :
    V x (d+1) (.relu a) (rel u) := by
  exact ⟨ha.wf,Nat.succ_le_succ ha.ht,⟨ha.ok,by rw [ha.eq]; exact h⟩,
    by simp [bindInput,E.ev,ha.eq]⟩

theorem zV (x : Seq) (d : Nat) : V x d (.wt 0) 0 := by
  constructor <;> simp [Ternary,depth,bindInput,Safe,E.ev]
theorem oneV (x : Seq) (d : Nat) : V x d (.wt 2) 1 := by
  constructor <;> simp [Ternary,depth,bindInput,Safe,E.ev]
theorem minusV (x : Seq) (d : Nat) : V x d (.wt (-2)) (-1) := by
  constructor <;> simp [Ternary,depth,bindInput,Safe,E.ev]

abbrev Rails := E × E
def read (p : Rails) := E.add p.1 p.2
def sub (a b : E) := E.relu (.add a (neg b))
def combine (p q : Rails) : Rails := (sub (read p) (read q), sub (read q) (read p))
theorem bitSmall (a : Bool) : (bv a).natAbs ≤ 2 := by cases a <;> decide
theorem smallSub (a b : Bool) : (bv a + -bv b).natAbs ≤ 2 := by cases a <;> cases b <;> decide
theorem smallRel (a b : Bool) : (rel (bv a + -bv b)).natAbs ≤ 2 := by cases a <;> cases b <;> decide
theorem combineV {p q : Rails} {s t : Bool} (h : V x d (read p) (bv s))
    (g : V x d (read q) (bv t)) : V x (d+1) (read (combine p q)) (bv (s ^^ t)) := by
  have b1 := rectV (addV h (negV g (bitSmall t)) (smallSub s t)) (smallRel s t)
  have b2 := rectV (addV g (negV h (bitSmall s)) (smallSub t s)) (smallRel t s)
  have eq : bv (s ^^ t) = rel (bv s + -bv t) + rel (bv t + -bv s) := by
    cases s <;> cases t <;> decide
  rw [eq]
  exact addV b1 b2 (by rw [← eq]; apply bitSmall)

def parity (x : Seq) (l : List Nat) := l.foldr (fun i b => x i ^^ b) false
theorem catParity (x : Seq) (a b : List Nat) :
    parity x (a ++ b) = (parity x a ^^ parity x b) := by
  induction a with
  | nil => simp [parity]
  | cons i a ih =>
    change (x i ^^ parity x (a++b)) = ((x i ^^ parity x a) ^^ parity x b)
    rw [ih, Bool.xor_assoc]

def tree : Nat → List Nat → Rails
  | 0, is => (match is with | [] => .wt 0 | i::_ => .lit i, .wt 0)
  | n+1, is => combine (tree n (is.take (2^n))) (tree n (is.drop (2^n)))

theorem parityV (x : Seq) (n : Nat) (l : List Nat) (h : l.length ≤ 2^n) :
    V x n (read (tree n l)) (bv (parity x l)) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact addV (zV x 0) (zV x 0) (by decide)
    | cons i is =>
      have : is = [] := List.eq_nil_of_length_eq_zero (by change is.length + 1 ≤ 1 at h; omega)
      subst is
      have w : V x 0 (.lit i) (bv (x i)) := by
        constructor <;> simp [bindInput,Safe,E.ev,depth,Ternary,bitSmall]
      simpa [parity,tree,read] using addV w (zV x 0) (by simpa using bitSmall (x i))
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have h₁ := ih (l.take (2^n)) (by rw [List.length_take];apply Nat.min_le_left)
    have h₂ := ih (l.drop (2^n)) (by rw [List.length_drop]; omega)
    simpa only [tree,← catParity,List.take_append_drop] using combineV h₁ h₂

def Fits (c : Code) : Prop := c.rows.length ≤ 8 ∧ ∀ g ∈ c.rows, (taps c g).length ≤ 15
instance (c : Code) : Decidable (Fits c) := by unfold Fits; infer_instance
def inputs (c : Code) (i : Nat) : List Nat :=
  if i<c.rows.length then (m c+i) :: taps c (c.rows[i]?.getD 0) else []
def bit (s : List Bool) (i : Nat) := s[i]?.getD false
def rails (c : Code) (i : Nat) := tree 4 (inputs c i)
theorem signalV (c : Code) (h : Fits c) (e : Nat) (s : List Bool) (i : Nat) :
    V (source c e s) 4 (read (rails c i)) (bv (bit (signal c e s) i)) := by
  have ht (g : Nat) : parity (source c e s) (taps c g) = sym c g e := by
    have aux (l : List Nat) (H : ∀ j ∈ l, j < m c) :
        parity (source c e s) l = parity (fun j => e.testBit j) l := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.forall_mem_cons] at H
        change (source c e s j ^^ parity _ l) = (e.testBit j ^^ parity _ l)
        rw [ih H.2];simp [source,H.1]
    apply aux
    intro j hj
    exact List.mem_range.mp (List.mem_filter.mp hj).1
  have hn : (inputs c i).length ≤ 2^4 := by
    by_cases hi : i<c.rows.length
    · simpa [inputs,hi] using (h.2 c.rows[i] (List.getElem_mem hi))
    · simp [inputs,hi]
  have eq : bit (signal c e s) i = parity (source c e s) (inputs c i) := by
    by_cases hi : i<c.rows.length
    · rw [inputs,ite_eq_left hi]
      change _ = (source c e s (m c+i) ^^ parity _ _)
      rw [ht];simp [bit,signal,hi,source,Bool.xor_comm,show ¬m c+i < m c by omega]
    · simp [inputs,hi,bit,signal,parity]
  rw [eq]; exact parityV _ 4 _ hn
end SurfaceCodeNVFP4.Shallow

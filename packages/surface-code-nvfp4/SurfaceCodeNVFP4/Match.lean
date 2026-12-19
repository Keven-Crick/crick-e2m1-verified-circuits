module
public import SurfaceCodeNVFP4.Shallow
@[expose] public section
namespace SurfaceCodeNVFP4.Shallow
set_option maxHeartbeats 1800000
variable {x : Seq} {d : Nat} {a b : E} {s t : Bool}

def both (a b : E) := E.relu (.add (.add a b) (.wt (-2)))
theorem bothV (ha : V x d a (bv s)) (hb : V x d b (bv t)) :
    V x (d+1) (both a b) (bv (s && t)) := by
  have h := addV ha hb (by cases s <;> cases t <;> decide)
  have k := addV h (minusV x d) (by cases s <;> cases t <;> decide)
  have e : bv (s && t) = rel (bv s + bv t + -1) := by cases s <;> cases t <;> decide
  rw [e];exact rectV k (by rw [← e];apply bitSmall)

def eq2 (a b : E) (u v : Bool) : E :=
  match u,v with
  | true,true => both a b
  | true,false => sub a b
  | false,true => sub b a
  | false,false => .relu (.add (.add (neg a) (neg b)) (.wt 2))

theorem eq2V (ha : V x d a (bv s)) (hb : V x d b (bv t)) (u v : Bool) :
    V x (d+1) (eq2 a b u v) (bv ((s == u) && (t == v))) := by
  cases u <;> cases v
  · have p := addV (negV ha (bitSmall s)) (negV hb (bitSmall t)) (by cases s <;> cases t <;> decide)
    have r := addV p (oneV x d) (by cases s <;> cases t <;> decide)
    have E₀ : bv ((s == false) && (t == false)) = rel (-bv s + -bv t + 1) := by
      cases s <;> cases t <;> decide
    rw [E₀];exact rectV r (by rw [← E₀];apply bitSmall)
  · have eq : bv ((s == false) && (t == true)) = rel (bv t + -bv s) := by cases s <;> cases t <;> decide
    rw [eq];exact rectV (addV hb (negV ha (bitSmall s)) (smallSub t s)) (smallRel t s)
  · have eq : bv ((s == true) && (t == false)) = rel (bv s + -bv t) := by cases s <;> cases t <;> decide
    rw [eq];exact rectV (addV ha (negV hb (bitSmall t)) (smallSub s t)) (smallRel s t)
  · simpa [eq2] using bothV ha hb

def matches2 (y : Nat → E) (w : List Bool) (j : Nat) :=
  eq2 (y j) (y (j+1)) (bit w j) (bit w (j+1))
def matches4 (y : Nat → E) (w : List Bool) (j : Nat) :=
  both (matches2 y w j) (matches2 y w (j+2))
def detector (y : Nat → E) (w : List Bool) :=
  both (matches4 y w 0) (matches4 y w 4)

theorem detV (y : Nat → E) (q : List Bool)
    (hy : ∀ i, V x d (y i) (bv (bit q i))) (w : List Bool)
    (hw : w.length = q.length) (h : q.length ≤ 8) :
    V x (d+3) (detector y w) (bv (q == w)) := by
  have h2 (j : Nat) := eq2V (hy j) (hy (j+1)) (bit w j) (bit w (j+1))
  have h4 (j : Nat) := bothV (h2 j) (h2 (j+2))
  have r := bothV (h4 0) (h4 4)
  dsimp only [detector,matches4,matches2]
  refine Eq.mp (congrArg (fun b => V x (d+3) (detector y w) (bv b)) ?_) r
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro hs
    obtain ⟨⟨⟨h0,h1⟩,⟨h2',h3⟩⟩,⟨⟨h4',h5⟩,⟨h6,h7⟩⟩⟩ := hs
    apply List.ext_getElem hw.symm
    intro i hq hw'
    have e : bit q i = bit w i := by
      have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    simpa [bit,hq,hw'] using e
  · rintro rfl; simp

-- A complete detector bank. Each row of the final matrix has a coefficient
-- of either zero or one at the column for each syndrome.
def reduceWords : Nat → (List Bool → E) → E
  | 0, f => f []
  | n+1, f => .add (reduceWords n (fun u => f (false::u)))
                   (reduceWords n (fun u => f (true::u)))

theorem uniqueSum (n : Nat) (q : List Bool) (hq : q.length=n) (f : List Bool → E)
    (p : Bool) (hf : ∀ w : List Bool, w.length=n → V x d (f w) (bv (p && (q == w)))) :
    V x d (reduceWords n f) (bv p) := by
  induction n generalizing q p f with
  | zero =>
    have g := List.eq_nil_of_length_eq_zero hq
    simpa [reduceWords,g] using hf [] rfl
  | succ n ih =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at hq
      have subcase (a : Bool) := ih q hq (fun u => f (a::u)) (p && (b == a)) (by
        intro w hw
        have h := hf (a::w) (by simp [hw])
        by_cases he : b = a
        · subst b; simpa [beq_iff_eq] using h
        · have hn : (b == a) = false := by simp [he]
          have no : (b::q == a::w) = false := by simp [he]
          simpa only [no,hn,Bool.and_false,Bool.false_and] using h)
      have e : bv p = bv (p && (b == false)) + bv (p && (b == true)) := by
        cases b <;> cases p <;> decide
      rw [e]
      exact addV (subcase false) (subcase true) (by rw [← e]; apply bitSmall)

def field (c : Code) (i : Nat) (w : List Bool) : Bool :=
  if i<c.rows.length then bit w i else (choose c w).testBit (i-c.rows.length)
def project (c : Code) (i : Nat) (f : List Bool → E) :=
  E.relu (reduceWords c.rows.length (fun w => if field c i w then f w else .wt 0))
def compileShallowQEC (c : Code) (i : Nat) : E :=
  project c i (detector (fun j => read (rails c j)))

theorem shallowV (c : Code) (h : Fits c) (e : Nat) (s : List Bool) (i : Nat) :
    V (source c e s) 8 (compileShallowQEC c i) (bv (field c i (signal c e s))) := by
  let q := signal c e s
  have hq : q.length=c.rows.length := by simp [q,signal]
  have r := uniqueSum (x:=source c e s) (d:=7) c.rows.length q hq
    (fun w => if field c i w then detector (fun j => read (rails c j)) w else .wt 0)
    (field c i q) (by
      intro w hw
      have k := detV _ q (signalV c h e s) w (hw.trans hq.symm) (hq ▸ h.1)
      by_cases eq : q=w
      · subst w;cases field c i q <;> simp <;> first | exact zV _ _ | simpa using k
      · have neq : (q == w) = false := by simp [eq]
        rw [neq] at k ⊢
        cases field c i w <;> simp <;> first | exact zV _ _ | exact k)
  have hrel (z : Bool) : rel (bv z) = bv z := by cases z <;> decide
  simpa only [compileShallowQEC,project,hrel] using rectV r (by rw [hrel];apply bitSmall)
end SurfaceCodeNVFP4.Shallow

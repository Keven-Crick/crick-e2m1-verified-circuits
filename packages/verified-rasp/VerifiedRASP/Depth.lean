module
public import VerifiedRASP.Lower
@[expose] public section
namespace VerifiedRASP
section
variable {R : Type}
def copies (l : List R) : Nat → List R
  | 0 => []
  | n+1 => copies l n ++ l
def padded (n : Nat) (x : R) (a : List R) := List.replicate (n+1) x ++ a
def pair (n : Nat) (x : R) (a b : List R) := padded n x a ++ padded n x b
def samples (n : Nat) (x : R) (a b tail : List R) (swap : Bool) : List R :=
  let c := pair n x a b
  (if swap then pair n x b a else c) ++ (copies c n ++ tail)
theorem inCopies (l : List R) (n : Nat) (x : R) (h : x ∈ copies l n) : x ∈ l := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [copies,List.mem_append] at h
    exact h.elim ih id
theorem mapped {S : Type} (f : R → S) (n : Nat) (x : R) (a b tail : List R) (sw : Bool) :
    (samples n x a b tail sw).map f = samples n (f x) (a.map f) (b.map f) (tail.map f) sw := by
  have h (l : List R) (i : Nat) : (copies l i).map f = copies (l.map f) i := by
    induction i <;> simp_all [copies]
  cases sw <;> simp [samples,pair,padded,h]
end
section
variable {R : Type} [LE R] [DecidableLE R] [Std.IsLinearOrder R] [Add R] [Mul R] [OfNat R 0]
variable (h : Cancellable R)
include h
theorem viewEq (n : Nat) (x : R) (a b tail : List R) :
    summary (samples n x a b tail false) = summary (samples n x a b tail true) := by
  simp only [samples,pair,padded,List.replicate_succ,List.cons_append,Bool.false_eq_true,↓reduceIte]
  apply sameSummary h
  intro u
  simp only [List.mem_cons,List.mem_append]; grind
omit h
variable (f : R → Scalar R → R) (x : R) (U : List R)
def localRows (f : R → Scalar R → R) (x : R) (U : List R) : List R → List R
  | [] => []
  | y::ys => f y (summary (ys.headD x :: U)) :: localRows f x U ys
include h in
theorem localizes (l tail : List R) (g : tail.headD x = x)
    (e : ∀ v, v ∈ tail ↔ v ∈ U) (s : ∀ v ∈ l, v ∈ U) (ne : tail ≠ []) :
    refineRows f (l ++ tail) = localRows f x U l ++ refineRows f tail := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have sub : ∀ v ∈ ys, v ∈ U := fun v hv => s v (List.mem_cons_of_mem _ hv)
    rw [List.cons_append,refineRows,localRows,List.cons_append,ih sub]
    have key : summary (ys ++ tail) = summary (ys.headD x :: U) := by
      cases ys with
      | nil =>
        cases tail with
        | nil => contradiction
        | cons z zs =>
          change z = x at g
          subst z
          apply sameSummary h
          intro v
          have := e v; simp [List.mem_cons] at *; grind
      | cons u us =>
        apply sameSummary h
        intro v
        change v ∈ u :: (us ++ tail) ↔ v ∈ u :: U
        simp only [List.mem_cons,List.mem_append] at *
        specialize sub v
        specialize e v
        grind
    rw [key]
omit [Std.IsLinearOrder R] [OfNat R 0] in
theorem splitLocal (l t : List R) (e : t.headD x = x) :
    localRows f x U (l ++ t) = localRows f x U l ++ localRows f x U t := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append,localRows,localRows,List.cons_append,ih]
    have z : (ys ++ t).headD x = ys.headD x := by cases ys <;> first | exact e | rfl
    rw [z]
omit [Std.IsLinearOrder R] [OfNat R 0] in
theorem paddedLocal (n : Nat) (a : List R) :
    localRows f x U (padded (n+1) x a) = padded n (f x (summary (x::U))) (localRows f x U (x::a)) := by
  have z (k : Nat) : localRows f x U (padded k x a) =
      List.replicate k (f x (summary (x::U))) ++ localRows f x U (x::a) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change localRows f x U (x::padded k x a) = _
      rw [localRows,ih,List.replicate_succ,List.cons_append]
      rfl
  exact z (n+1)
omit [Std.IsLinearOrder R] [OfNat R 0] in
theorem pairLocal (n : Nat) (a b : List R) :
    localRows f x U (pair (n+1) x a b) =
      pair n (f x (summary (x::U))) (localRows f x U (x::a)) (localRows f x U (x::b)) := by
  unfold pair
  rw [splitLocal f x U _ _ (by rfl),paddedLocal,paddedLocal]
omit [Std.IsLinearOrder R] [OfNat R 0] in
theorem copiedLocal (l : List R) (k : Nat) (e : l.headD x = x) :
    localRows f x U (copies l k) = copies (localRows f x U l) k := by
  induction k with
  | zero => rfl
  | succ n ih => rw [copies,copies,splitLocal f x U _ _ e,ih]
include h in
theorem shrink (n : Nat) (a b t : List R) (s : Bool) :
    let tail := pair (n+1) x a b ++ t
    refineRows f (samples (n+1) x a b t s) =
    samples n (f x (summary (x::tail))) (localRows f x tail (x::a)) (localRows f x tail (x::b))
      (refineRows f tail) s := by
  let u := pair (n+1) x a b
  let v := if s then pair (n+1) x b a else u
  let w := u ++ t
  have first : ∀ z ∈ v, z ∈ u := by
    intro z
    cases s <;> simp [v,u,pair,or_comm]
  have sub : ∀ z ∈ v ++ copies u n, z ∈ w := by
    intro z hz
    apply List.mem_append_left
    exact (List.mem_append.mp hz).elim (first z) (inCopies u n z)
  change refineRows f (v ++ ((copies u n ++ u) ++ t)) = _
  rw [List.append_assoc,← List.append_assoc,localizes h f x w _ (u ++ t) rfl (fun _ => Iff.rfl) sub (by simp [u,pair,padded])]
  have hd : (copies u n).headD x = x := by
    induction n with
    | zero => rfl
    | succ k ih =>
      have aux (i : Nat) : copies u (i+1) = u ++ copies u i := by
        induction i with
        | zero => simp [copies]
        | succ j h' => rw [copies, h',List.append_assoc,← copies,h']
      rw [aux]; rfl
  rw [splitLocal f x w _ _ hd,copiedLocal f x w _ _ rfl]
  cases s <;> simp only [samples,v,w,u,Bool.false_eq_true,↓reduceIte,pairLocal,List.append_assoc]
include h in
theorem universalCollision (fs : List (R → Scalar R → R)) (a b t : List R) :
    summaries fs (samples fs.length x a b t false) = summaries fs (samples fs.length x a b t true) := by
  induction fs generalizing x a b t with
  | nil => rw [summaries,summaries,viewEq h]
  | cons g fs ih =>
    rw [summaries,summaries,viewEq h,List.length_cons,shrink h g x,shrink h g x]
    exact congrArg (List.cons _) (ih _ _ _ _)
end

theorem skipEquals (l : List PairBit) (n : Nat) :
    less (List.replicate n eqTag ++ l) = less l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,less]
    exact ih

theorem noFixed {R : Type} [LE R] [DecidableLE R] [Std.IsLinearOrder R] [Add R] [Mul R] [OfNat R 0]
    (h : Cancellable R) (emb : PairBit → R) (fs : List (R → Scalar R → R)) (out : List (Scalar R) → Bool) :
    ¬∀ w : List PairBit, w ≠ [] → out (summaries fs (w.map emb)) = less w := by
  intro all
  let w := samples fs.length eqTag [ltTag] [gtTag] []
  have ne (s : Bool) : w s ≠ [] := by
    cases s <;> simp [w,samples,pair,padded]
  have p := all _ (ne false)
  have q := all _ (ne true)
  unfold w at p q
  rw [mapped,universalCollision h] at p
  rw [mapped] at q
  have g := p.symm.trans q
  simp only [samples,pair,padded,Bool.false_eq_true,↓reduceIte,List.append_assoc,skipEquals] at g
  contradiction
end VerifiedRASP

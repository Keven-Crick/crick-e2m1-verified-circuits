module
public import VerifiedRASP.Tiny
@[expose] public section
namespace VerifiedRASP
set_option maxHeartbeats 1200000
theorem wordValue (a b : Bits) (L : Nat) : bval (less (word a b L)) =
    if unsigned a L < unsigned b L then 1 else 0 := by
  rw [← (compareMath a b L).1]
  suffices less (word a b L) = carry true a b L by rw [this]
  induction L with
  | zero => rfl
  | succ t ih =>
    rw [word,less,carry,ih]
    cases a t <;> cases b t <;> rfl
theorem noHead (c : Bool) : ¬∀ w : List PairBit, w ≠ [] → c = less w := by
  intro h
  have p := h [ltTag] (by decide)
  have t := h [gtTag] (by decide)
  exact absurd (p.symm.trans t) (by decide)
section
variable {R : Type} [LE R] [DecidableLE R] [Std.IsLinearOrder R] [Add R]
theorem orderSwap (h : StrictSum R) (s : AffScore R) :
    oneView [eqTag,(true,true),ltTag,gtTag] s =
    oneView [eqTag,(true,true),gtTag,ltTag] s := by
  let f := s.val
  have e := s.property
  change f eqTag + f (true,true) = f ltTag + f gtTag at e
  by_cases p : f gtTag ≤ f ltTag
  · by_cases q : f ltTag ≤ f gtTag
    · have t := Std.le_antisymm q p
      rw [t] at e
      have u : f gtTag ≤ f (true,true) ∨ f gtTag ≤ f eqTag := by
        by_cases k : f gtTag ≤ f (true,true)
        · exact .inl k
        exact .inr (Classical.byContradiction (fun g => h _ _ _ g k e))
      change best f _ = best f _
      simp only [best,p,q,↓reduceIte]
      by_cases a : f gtTag ≤ f (true,true)
      · simp [t,a]
      simp [t,a,u.resolve_left a]
    change best f _ = best f _
    simp only [best,p,q,↓reduceIte]
  have q := Std.le_of_not_ge p
  change best f _ = best f _
  simp only [best,p,q,↓reduceIte]
theorem noOne (h : StrictSum R) (out : (AffScore R → Option PairBit) → Bool) :
    ¬∀ w : List PairBit, w ≠ [] → out (oneView w) = less w := by
  intro t
  have p := t [eqTag,(true,true),ltTag,gtTag] (by decide)
  have q := t [eqTag,(true,true),gtTag,ltTag] (by decide)
  rw [funext (orderSwap h)] at p
  exact absurd (p.symm.trans q) (by decide)
omit [Add R] in
theorem bestSpec (f : R → R) {l : List R} {v : R} (h : best f l = some v) :
    v ∈ l ∧ ∀ x ∈ l, f x ≤ f v := by
  induction l generalizing v with
  | nil => contradiction
  | cons a l ih =>
    rw [best] at h
    cases t : best f l with
    | none =>
      rw [t] at h
      cases h
      cases l with
      | nil => simp [Std.le_refl]
      | cons b l =>
        rw [best] at t
        split at t <;> try contradiction
        split at t <;> contradiction
    | some b =>
      obtain ⟨g,u⟩ := ih t
      rw [t] at h
      dsimp at h
      split at h
      next p =>
        cases h
        refine ⟨by simp,fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl|r
        · exact Std.le_refl _
        exact Std.le_trans (u x r) p
      next p =>
        cases h
        refine ⟨by simp [g],fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl|r
        · exact Std.le_of_not_ge p
        exact u _ r
omit [Std.IsLinearOrder R] [Add R] in
theorem bestSome (f : R → R) (a : R) (l : List R) : ∃ v, best f (a::l) = some v := by
  rw [best]
  split
  · exact ⟨_,rfl⟩
  split <;> exact ⟨_,rfl⟩
variable [Mul R] [OfNat R 0]
theorem sameSummary (h : Cancellable R) (a : R) (l r : List R)
    (e : ∀ x, x ∈ a::l ↔ x ∈ a::r) : summary (a::l) = summary (a::r) := by
  funext p c
  by_cases z : p=0
  · subst p
    simp only [summary,h.2.1,best,Std.le_refl,↓reduceIte]
    split <;> split <;> rfl
  let f := fun x => p*x+c
  obtain ⟨u,hu⟩ := bestSome f a l
  obtain ⟨v,hv⟩ := bestSome f a r
  change best f _ = best f _
  rw [hu,hv]
  obtain ⟨p1,p2⟩ := bestSpec f hu
  obtain ⟨q1,q2⟩ := bestSpec f hv
  have eq := Std.le_antisymm (q2 _ ((e u).mp p1)) (p2 _ ((e v).mpr q1))
  exact congrArg some (h.2.2 p u v z (h.1 _ _ _ eq))
def segment (x a b i j : R) : List R := [x,x,i,x,j,x,a,b]
theorem scalarSwap (h : Cancellable R) (F : R → Scalar R → R) (x a b : R) :
    summary (refineRows F (segment x a b a b)) = summary (refineRows F (segment x a b b a)) := by
  have e1 := sameSummary h x [a,x,b,x,a,b] [b,x,a,x,a,b] (by intro u; simp; grind)
  have e2 := sameSummary h a [x,b,x,a,b] [x,a,b] (by intro u; simp; grind)
  have e3 := sameSummary h b [x,a,x,a,b] [x,a,b] (by intro u; simp; grind)
  have e4 := sameSummary h x [b,x,a,b] [a,b] (by intro u; simp; grind)
  have e5 := sameSummary h x [a,x,a,b] [a,b] (by intro u; simp; grind)
  simp only [segment,refineRows,e1,e2,e3,e4,e5]
  apply sameSummary h
  intro u
  simp only [List.mem_cons,List.not_mem_nil]
  grind
theorem noScalar (h : Cancellable R) (emb : PairBit → R) (F : R → Scalar R → R)
    (out : Scalar R → Scalar R → Bool) :
    ¬∀ w : List PairBit, w ≠ [] → twoScalar emb F out w = less w := by
  intro g
  let x := eqTag
  let a := ltTag
  let b := gtTag
  have p := g [x,x,a,x,b,x,a,b] (by simp)
  have q := g [x,x,b,x,a,x,a,b] (by simp)
  have eq : twoScalar emb F out [x,x,a,x,b,x,a,b] = twoScalar emb F out [x,x,b,x,a,x,a,b] := by
    unfold twoScalar
    congr 1
    · simp only [List.map_cons,List.map_nil]
      apply sameSummary h
      intro u; simp; grind
    exact scalarSwap h F (emb x) (emb a) (emb b)
  exact absurd (p.symm.trans (eq.trans q)) (by unfold x a b; decide)
end
end VerifiedRASP

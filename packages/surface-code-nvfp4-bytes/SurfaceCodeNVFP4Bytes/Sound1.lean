import SurfaceCodeNVFP4Bytes.LowerL3
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! Semantics of coefficient maps, and the expression-level lemmas. -/

/-- value of key `k` against a layer value vector: key 0 is the constant 1, key j+1 is entry j. -/
def kv (v : List Int) : Nat → Int
  | 0 => 1
  | j+1 => v.getD j 0
def dot (c : Coef) (v : List Int) : Int := (c.map fun p => p.2 * kv v p.1).sum

theorem dot_nil (v : List Int) : dot [] v = 0 := rfl
theorem dot_cons (p : Nat × Int) (c : Coef) (v : List Int) : dot (p :: c) v = p.2 * kv v p.1 + dot c v := by
  simp [dot]
theorem dot_append (a b : Coef) (v : List Int) : dot (a ++ b) v = dot a v + dot b v := by
  simp [dot, List.sum_append]

theorem dot_mergeF (v : List Int) : ∀ (n : Nat) (a b : Coef), dot (mergeF n a b) v = dot a v + dot b v
  | 0, a, b => by simp [mergeF, dot_append]
  | _+1, [], b => by simp [mergeF, dot_nil]
  | _+1, (k,w)::a, [] => by simp [mergeF, dot_nil]
  | n+1, (k,w)::a, (k',w')::b => by
    simp only [mergeF]
    split
    · rw [dot_cons, dot_mergeF v n a ((k',w')::b), dot_cons, dot_cons]; simp only; omega
    · split
      · rw [dot_cons, dot_mergeF v n ((k,w)::a) b, dot_cons, dot_cons]; simp only; omega
      · have hk : k = k' := by omega
        subst hk
        split
        · rename_i h; have : w + w' = 0 := by simpa using h
          rw [dot_mergeF v n a b, dot_cons, dot_cons]
          have h2 : w * kv v k + w' * kv v k = 0 := by rw [← Int.add_mul, this, Int.zero_mul]
          simp only; omega
        · rw [dot_cons, dot_mergeF v n a b, dot_cons, dot_cons]; simp only; rw [Int.add_mul]; omega

theorem dot_plusC (a b : Coef) (v : List Int) : dot (plusC a b) v = dot a v + dot b v := dot_mergeF v _ a b

theorem dot_neg (c : Coef) (v : List Int) : dot (c.map fun p => (p.1, -p.2)) v = - dot c v := by
  induction c with
  | nil => rfl
  | cons p c ih => simp only [List.map_cons, dot_cons, ih]; rw [Int.neg_mul]; omega

/-- all keys are the bias key -/
def BiasOnly (c : Coef) : Prop := ∀ p ∈ c, p.1 = 0
theorem dot_biasOnly (c : Coef) (h : BiasOnly c) (v w : List Int) : dot c v = dot c w := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    rw [dot_cons, dot_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have : p.1 = 0 := h p List.mem_cons_self
    rw [this]; rfl
theorem nonBias_false {c : Coef} (h : nonBias c = false) : BiasOnly c := by
  intro p hp
  simp [nonBias, List.any_eq_false] at h
  exact h p.1 p.2 hp

/-- a tagged map: its value is the dot product at the layer it is tagged with (bias-only maps are layer-independent). -/
def tv (V : Nat → List Int) (t : TC) : Int := dot t.c (V (t.lv.getD 0))
/-- tag discipline: an untagged map is bias-only -/
def TInv (t : TC) : Prop := t.lv = none → BiasOnly t.c

/-- evaluation of an open stage tree with leaf `lit j` read from `env j`. -/
def evL (env : Nat → Int) : E → Int
  | .lit i => env i.toNat
  | .wt w => w / 2
  | .add a b => evL env a + evL env b
  | .mul a b => evL env a * evL env b
  | .relu a => rel (evL env a)
  | .win a b x y => if evL env a ≥ evL env b then evL env x else evL env y

theorem ev_bind (x : Seq) : ∀ t : E, (bindInput x t).ev id = evL (fun j => bv (x j)) t
  | .lit i => rfl
  | .wt w => rfl
  | .add a b => by simp [bindInput, E.ev, evL, ev_bind x a, ev_bind x b]
  | .mul a b => by simp [bindInput, E.ev, evL, ev_bind x a, ev_bind x b]
  | .relu a => by simp [bindInput, E.ev, evL, ev_bind x a]
  | .win a b c d => by simp [bindInput, E.ev, evL, ev_bind x a, ev_bind x b, ev_bind x c, ev_bind x d]

theorem evL_splice (env : Nat → Int) (f : Nat → E) : ∀ t : E,
    evL env (splice f t) = evL (fun j => evL env (f j)) t
  | .lit i => rfl
  | .wt w => rfl
  | .add a b => by simp [splice, evL, evL_splice env f a, evL_splice env f b]
  | .mul a b => by simp [splice, evL, evL_splice env f a, evL_splice env f b]
  | .relu a => by simp [splice, evL, evL_splice env f a]
  | .win a b c d => by simp [splice, evL, evL_splice env f a, evL_splice env f b, evL_splice env f c, evL_splice env f d]

end LowerL3

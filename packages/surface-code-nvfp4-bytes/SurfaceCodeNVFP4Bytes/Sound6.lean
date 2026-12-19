import SurfaceCodeNVFP4Bytes.Sound5
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! `emit` over a list, and the dense-row lemma. -/

theorem emit_ext (refs : List TC) (lv : Nat) : ∀ (l : List E) (st : St) (xs : List TC) (st' : St),
    emit refs lv l st = some (xs, st') → Ext st st'
  | [], st, xs, st', h => by simp [emit] at h; rw [← h.2]; exact Ext.refl _
  | e::es, st, xs, st', h => by
    rw [emit_cons] at h
    cases hg : go refs e lv (lv == 8) st with
    | none => simp [hg] at h
    | some p =>
      simp only [hg, Option.bind_some] at h
      cases he : emit refs lv es p.2 with
      | none => simp [he] at h
      | some q =>
        simp only [he, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact (go_ext refs e lv _ st p.1 p.2 hg).trans (emit_ext refs lv es p.2 q.1 q.2 he)

theorem emit_sound (K : St) (V : Nat → List Int) (b : Nat) (hV : HV K V b) (hnn : Hnn V) (hb : b ≤ 7)
    (env : Nat → Int) (refs : List TC) (href : ∀ j t, refs[j]? = some t → tv V t = env j ∧ GoodT b t) (lv : Nat) :
    ∀ (l : List E) (st : St) (xs : List TC) (st' : St), emit refs lv l st = some (xs, st') → st.length = 8 → Ext st' K →
      xs.length = l.length ∧ ∀ (i : Nat) (t : TC) (e : E), xs[i]? = some t → l[i]? = some e → tv V t = evL env e ∧ GoodT b t
  | [], st, xs, st', h, _, _ => by
    simp [emit] at h; rw [h.1]; exact ⟨rfl, fun i t e ht => by simp at ht⟩
  | e::es, st, xs, st', h, hl, hK => by
    rw [emit_cons] at h
    cases hg : go refs e lv (lv == 8) st with
    | none => simp [hg] at h
    | some p =>
      simp only [hg, Option.bind_some] at h
      cases he : emit refs lv es p.2 with
      | none => simp [he] at h
      | some q =>
        simp only [he, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := go_ext refs e lv _ st p.1 p.2 hg
        have e2 := emit_ext refs lv es p.2 q.1 q.2 he
        obtain ⟨v0, g0⟩ := go_sound K V b hV hnn hb env refs href e lv (lv == 8) st p.1 p.2 hg (by simp) hl (e2.trans hK)
        obtain ⟨len, rest⟩ := emit_sound K V b hV hnn hb env refs href lv es p.2 q.1 q.2 he (e1.1 ▸ hl) hK
        refine ⟨by simp [len], fun i t e' ht he' => ?_⟩
        cases i with
        | zero => simp at ht he'; rw [← ht, ← he']; exact ⟨v0, g0⟩
        | succ i => simp at ht he'; exact rest i t e' ht he'

/-! dense rows -/
def rowDot (row x : List Int) : Int := (List.zipWith (· * ·) row (x ++ [1])).sum

theorem sweep_sum : ∀ (k col : Nat) (ks : Coef) (xs : List Int), xs.length = k → SortedK ks →
    (∀ p ∈ ks, col < p.1 ∧ p.1 ≤ col + k) →
    (List.zipWith (· * ·) (sweep col k ks) xs).sum = (ks.map fun p => p.2 * xs.getD (p.1 - col - 1) 0).sum
  | 0, col, ks, xs, hx, _, hr => by
    cases ks with
    | nil => simp [sweep]
    | cons p t => have := hr p List.mem_cons_self; omega
  | k+1, col, [], xs, hx, _, _ => by
    match xs, hx with
    | y::ys, hx =>
      simp only [sweep, List.zipWith_cons_cons, List.sum_cons, List.map_nil, List.sum_nil]
      have := sweep_sum k (col+1) [] ys (by simpa using hx) List.Pairwise.nil (by simp)
      simp at this; rw [this]; simp
  | k+1, col, (j,v)::t, xs, hx, hs, hr => by
    match xs, hx with
    | y::ys, hx =>
      have hys : ys.length = k := by simpa using hx
      have hs' := List.pairwise_cons.mp hs
      have hj := hr (j,v) List.mem_cons_self
      simp only [sweep]
      split
      · rename_i hjc
        have hjc : j = col + 1 := by simpa using hjc
        simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
        rw [sweep_sum k (col+1) t ys hys hs'.2 (fun p hp => by have := hs'.1 p hp; have := hr p (List.mem_cons_of_mem _ hp); simp at *; omega)]
        have : j - col - 1 = 0 := by omega
        rw [this]; simp only [List.getD_cons_zero]
        congr 1
        apply congrArg List.sum; apply List.map_congr_left; intro p hp
        have := hs'.1 p hp
        have e : p.1 - col - 1 = (p.1 - (col + 1) - 1) + 1 := by omega
        rw [e, List.getD_cons_succ]
      · rename_i hjc
        have hjc : j ≠ col + 1 := by simpa using hjc
        simp only [List.zipWith_cons_cons, List.sum_cons, Int.zero_mul, Int.zero_add]
        have hr' : ∀ p ∈ (j,v)::t, col + 1 < p.1 ∧ p.1 ≤ col + 1 + k := by
          intro p hp
          have h1 := hr p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp at h1 ⊢; omega
          · have := hs'.1 p hp'; simp at this; omega
        rw [sweep_sum k (col+1) ((j,v)::t) ys hys hs hr']
        apply congrArg List.sum; apply List.map_congr_left; intro p hp
        have h1 := hr p hp
        have h2 : col + 1 < p.1 := by
          rcases List.mem_cons.mp hp with rfl | hp
          · omega
          · have := hs'.1 p hp; simp at this; omega
        have e : p.1 - col - 1 = (p.1 - (col + 1) - 1) + 1 := by omega
        rw [e, List.getD_cons_succ]

theorem length_sweep : ∀ (k col : Nat) (ks : Coef), (sweep col k ks).length = k
  | 0, _, _ => by simp [sweep]
  | k+1, col, [] => by simp [sweep, length_sweep k]
  | k+1, col, (j,v)::t => by simp only [sweep]; split <;> simp [length_sweep k]

theorem length_rowOf (n : Nat) (key : Coef) : (rowOf n key).length = n + 1 := by
  unfold rowOf; split <;> simp [length_sweep]

theorem rowDot_rowOf (n : Nat) (key : Coef) (x : List Int) (hx : x.length = n) (hs : SortedK key)
    (hr : ∀ p ∈ key, p.1 ≤ n) : rowDot (rowOf n key) x = dot key x := by
  have hzip : ∀ (s : List Int) (b : Int), s.length = n →
      (List.zipWith (· * ·) (s ++ [b]) (x ++ [1])).sum = (List.zipWith (· * ·) s x).sum + b := by
    intro s b hs'
    rw [List.zipWith_append (by omega)]; simp
  -- all keys >= 1 part
  have hpos : ∀ (t : Coef), SortedK t → (∀ p ∈ t, 0 < p.1 ∧ p.1 ≤ n) →
      (List.zipWith (· * ·) (sweep 0 n t) x).sum = dot t x := by
    intro t ht htr
    rw [sweep_sum n 0 t x hx ht (fun p hp => by have := htr p hp; omega)]
    unfold dot; apply congrArg List.sum; apply List.map_congr_left; intro p hp
    obtain ⟨j, hj⟩ : ∃ j, p.1 = j + 1 := ⟨p.1 - 1, by have := htr p hp; omega⟩
    rw [hj]; simp [kv]
  match key, hs, hr with
  | [], _, _ =>
    have : rowOf n [] = sweep 0 n [] ++ [0] := rfl
    rw [rowDot, this, hzip _ _ (length_sweep _ _ _), hpos [] List.Pairwise.nil (by simp)]; simp
  | (0, b)::t, hs, hr =>
    have : rowOf n ((0, b)::t) = sweep 0 n t ++ [b] := rfl
    have hs' := List.pairwise_cons.mp hs
    rw [rowDot, this, hzip _ _ (length_sweep _ _ _), hpos t hs'.2 (fun p hp => ⟨by have := hs'.1 p hp; simpa using this, hr p (List.mem_cons_of_mem _ hp)⟩)]
    rw [dot_cons]; simp [kv]; omega
  | (k+1, b)::t, hs, hr =>
    have : rowOf n ((k+1, b)::t) = sweep 0 n ((k+1, b)::t) ++ [0] := rfl
    have hs' := List.pairwise_cons.mp hs
    rw [rowDot, this, hzip _ _ (length_sweep _ _ _), hpos _ hs (fun p hp => by
      refine ⟨?_, hr p hp⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp
      · have := hs'.1 p hp'; simp at this; omega)]
    simp

end LowerL3

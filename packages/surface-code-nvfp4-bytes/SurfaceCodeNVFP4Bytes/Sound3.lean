import SurfaceCodeNVFP4Bytes.Sound2
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! State extension and layer lookups. -/
def Ext (st st' : St) : Prop := st.length = st'.length ∧ ∀ l, (st.getD l []) <+: (st'.getD l [])

theorem Ext.refl (st : St) : Ext st st := ⟨rfl, fun _ => List.prefix_refl _⟩
theorem Ext.trans {a b c : St} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨h1.1.trans h2.1, fun l => (h1.2 l).trans (h2.2 l)⟩

theorem length_setAt : ∀ (l : Nat) (v : List Coef) (st : St), (setAt l v st).length = st.length
  | _, _, [] => rfl
  | l, v, x::xs => by
    simp only [setAt]; split
    · rfl
    · simp [length_setAt (l-1) v xs]

theorem getD_setAt : ∀ (l : Nat) (v : List Coef) (st : St) (j : Nat), l < st.length →
    (setAt l v st).getD j [] = if j = l then v else st.getD j []
  | _, _, [], _, h => by simp at h
  | l, v, x::xs, j, h => by
    simp only [setAt]
    split
    · rename_i hl; have : l = 0 := by simpa using hl
      subst this; cases j <;> simp
    · rename_i hl; have hl' : l ≠ 0 := by simpa using hl
      cases j with
      | zero => simp; omega
      | succ j =>
        simp only [List.getD_cons_succ]
        rw [getD_setAt (l-1) v xs j (by simp at h; omega)]
        by_cases hj : j = l - 1
        · simp [hj]; omega
        · have : ¬ (j+1 = l) := by omega
          simp [hj, this]

theorem ext_setAt (st : St) (l : Nat) (k : Coef) (hl : l < st.length) :
    Ext st (setAt l (layerAt st l ++ [k]) st) := by
  refine ⟨(length_setAt _ _ _).symm, fun j => ?_⟩
  rw [getD_setAt l _ st j hl]
  split
  · rename_i h; subst h; exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem idxOf_spec : ∀ (k : Coef) (L : List Coef) (i : Nat), idxOf k L = some i → L[i]? = some k
  | _, [], _, h => by simp [idxOf] at h
  | k, x::xs, i, h => by
    simp only [idxOf] at h
    split at h
    · rename_i hx; simp at h; subst h; simp at hx ⊢; exact hx
    · cases i with
      | zero => simp at h
      | succ i =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, ha, e⟩ := h
        have : a = i := by omega
        subst this
        simpa using idxOf_spec k xs a ha

theorem prefix_getElem? {a b : List Coef} (h : a <+: b) {i : Nat} {k : Coef} (hi : a[i]? = some k) : b[i]? = some k := by
  obtain ⟨t, rfl⟩ := h
  have hlt : i < a.length := by
    rcases Nat.lt_or_ge i a.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; simp at hi
  rw [List.getElem?_append_left hlt]; exact hi

end LowerL3

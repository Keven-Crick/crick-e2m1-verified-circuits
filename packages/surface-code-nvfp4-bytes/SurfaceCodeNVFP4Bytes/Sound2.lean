import SurfaceCodeNVFP4Bytes.Sound1
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! Key discipline of coefficient maps: strictly increasing keys, preserved by merge and negation. -/

def SortedK (c : Coef) : Prop := c.Pairwise (fun p q => p.1 < q.1)

theorem mem_mergeF : ∀ (n : Nat) (a b : Coef) (q : Nat × Int), q ∈ mergeF n a b → (∃ p ∈ a, p.1 = q.1) ∨ (∃ p ∈ b, p.1 = q.1)
  | 0, a, b, q, h => by
    simp only [mergeF, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl ⟨q, h, rfl⟩
    · exact Or.inr ⟨q, h, rfl⟩
  | _+1, [], b, q, h => Or.inr ⟨q, by simpa [mergeF] using h, rfl⟩
  | _+1, (k,w)::a, [], q, h => Or.inl ⟨q, by simpa [mergeF] using h, rfl⟩
  | n+1, (k,w)::a, (k',w')::b, q, h => by
    simp only [mergeF] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨(k,w), List.mem_cons_self, rfl⟩
      · rcases mem_mergeF n a _ q h with ⟨p, hp, e⟩ | hb
        · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, e⟩
        · exact Or.inr hb
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr ⟨(k',w'), List.mem_cons_self, rfl⟩
        · rcases mem_mergeF n _ b q h with ha | ⟨p, hp, e⟩
          · exact Or.inl ha
          · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, e⟩
      · have hk : k = k' := by omega
        have hsub : ∀ q ∈ mergeF n a b, (∃ p ∈ (k,w)::a, p.1 = q.1) ∨ (∃ p ∈ (k',w')::b, p.1 = q.1) := by
          intro q hq
          rcases mem_mergeF n a b q hq with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
          · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, e⟩
          · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, e⟩
        split at h
        · exact hsub q h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ⟨(k,w), List.mem_cons_self, rfl⟩
          · exact hsub q h

theorem sorted_mergeF : ∀ (n : Nat) (a b : Coef), a.length + b.length ≤ n → SortedK a → SortedK b → SortedK (mergeF n a b)
  | 0, a, b, hn, ha, hb => by
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst a; subst b; exact List.Pairwise.nil
  | _+1, [], b, _, _, hb => by simpa [mergeF] using hb
  | _+1, (k,w)::a, [], _, ha, _ => by simpa [mergeF] using ha
  | n+1, (k,w)::a, (k',w')::b, hn, ha, hb => by
    have ha' := List.pairwise_cons.mp ha; have hb' := List.pairwise_cons.mp hb
    simp only [List.length_cons] at hn
    simp only [mergeF]
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨?_, sorted_mergeF n a _ (by simp; omega) ha'.2 hb⟩
      intro q hq
      rcases mem_mergeF n a _ q hq with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
      · rw [← e]; exact ha'.1 p hp
      · rw [← e]; rcases List.mem_cons.mp hp with rfl | hp
        · exact hlt
        · exact Nat.lt_trans hlt (hb'.1 p hp)
    · split
      · rename_i _ hlt
        refine List.pairwise_cons.mpr ⟨?_, sorted_mergeF n _ b (by simp; omega) ha hb'.2⟩
        intro q hq
        rcases mem_mergeF n _ b q hq with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
        · rw [← e]; rcases List.mem_cons.mp hp with rfl | hp
          · exact hlt
          · exact Nat.lt_trans hlt (ha'.1 p hp)
        · rw [← e]; exact hb'.1 p hp
      · rename_i h1 h2
        have hk : k = k' := by omega
        have tail := sorted_mergeF n a b (by omega) ha'.2 hb'.2
        split
        · exact tail
        · refine List.pairwise_cons.mpr ⟨?_, tail⟩
          intro q hq
          rcases mem_mergeF n a b q hq with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
          · rw [← e]; exact ha'.1 p hp
          · rw [← e, hk]; exact hb'.1 p hp

theorem sorted_plusC (a b : Coef) (ha : SortedK a) (hb : SortedK b) : SortedK (plusC a b) :=
  sorted_mergeF _ a b (Nat.le_refl _) ha hb

theorem mem_plusC {a b : Coef} {q : Nat × Int} (h : q ∈ plusC a b) : (∃ p ∈ a, p.1 = q.1) ∨ (∃ p ∈ b, p.1 = q.1) :=
  mem_mergeF _ a b q h

theorem sorted_neg (c : Coef) (h : SortedK c) : SortedK (c.map fun p => (p.1, -p.2)) := by
  unfold SortedK at *; rw [List.pairwise_map]; exact h.imp (fun hh => hh)

/-- a sorted bias-only map has at most one entry -/
theorem biasOnly_sorted_short (c : Coef) (hb : BiasOnly c) (hs : SortedK c) : c.length ≤ 1 := by
  match c, hb, hs with
  | [], _, _ => simp
  | [_], _, _ => simp
  | p::q::r, hb, hs =>
    have h1 := hb p List.mem_cons_self
    have h2 := hb q (List.mem_cons_of_mem _ List.mem_cons_self)
    have := (List.pairwise_cons.mp hs).1 q List.mem_cons_self
    omega

end LowerL3

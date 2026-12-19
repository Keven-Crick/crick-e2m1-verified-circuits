module
public import NoisySurfaceCodeNVFP4.Spec
@[expose] public section
namespace NoisySurfaceCodeNVFP4
theorem pattern_ok (b d : Nat) (l s : List Bool) (a : Seq) (hl : l.length = s.length)
    (h : d + s.length ≤ b) (ha : ∀ i, i < s.length → a (d+i) = s[i]?.getD false) :
    val b a (patternF d l) = true ↔ l = s := by
  induction l generalizing d s with
  | nil => cases s <;> simp_all [patternF,val]
  | cons z l ih =>
    cases s with
    | nil => simp at hl
    | cons y s =>
      simp only [List.length_cons] at h hl
      have next := ih (d+1) s (by omega) (by omega) (by
        intro i hi
        rw [show d+1+i=d+(i+1) by omega]
        exact ha (i+1) (by simp [hi]))
      have e : a d = y := ha 0 (by simp)
      cases z <;> cases y <;> simp [patternF,val,show d < b by omega,e,next]

theorem any_ok (b : Nat) (a : Seq) (l : List Formula) :
    val b a (anyF l) = true ↔ ∃ u ∈ l, val b a u = true := by
  induction l with
  | nil => simp [anyF,val]
  | cons u l ih =>
    change (!((!val b a u) && val b a (l.foldr (fun f g => .join false (.inv f) g) (.inv .zero)))) = true ↔ _
    change (!val b a (l.foldr (fun f g => .join false (.inv f) g) (.inv .zero))) = true ↔ _ at ih
    cases h : val b a u <;> simp [h,← ih]

theorem tweak_ok (c : Code) (s : List Bool) (hs : s.length = c.rows.length) (a : Seq)
    (ha : ∀ i, i < s.length → a (sb c+i) = s[i]?.getD false) (i : Nat) :
    val (cb c) a (tweakF c i) = (tweak c s).testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [tweakF,any_ok]
  constructor
  · rintro ⟨u,h,hu⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hz
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm
    have eq := (pattern_ok (cb c) (sb c) (syn c e) s a (by simp [syn,hs])
      (by unfold cb sb p; omega) ha).mp hu
    simpa only [eq] using hb
  intro h
  unfold tweak hit at h
  cases he : (IE c).find? (fun u => syn c u == s) with
  | none => simp [he] at h
  | some e =>
    have hm := List.mem_of_find?_eq_some he
    have eq : syn c e = s := by have en := List.find?_some he; simpa using en
    refine ⟨patternF (sb c) (syn c e), List.mem_map.mpr ⟨(syn c e,tweak c (syn c e)),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,hm,rfl⟩,?_⟩,rfl⟩,?_⟩
    · simpa only [eq,tweak,hit] using h
    exact (pattern_ok (cb c) (sb c) (syn c e) s a (by simp [syn,hs])
      (by unfold cb sb p; omega) ha).mpr eq

theorem compiled_exact (c : Code) (f : Format) (a : Bank) (t : Nat) (s : List Bool)
    (hs : s.length = c.rows.length) (ha : ∀ i, i < s.length → a (sb c+i) t = s[i]?.getD false) :
    Reads c f a t (tweak c s) := by
  let u := eval (delay (p c)) a
  obtain ⟨_,w⟩ := block_ok ((List.range (m c)).map (tweakF c)) (cb c) (cb c) (t+1) u
    (fun i => u i (t+1)) (fun _ _ => rfl) (by omega)
  intro i hi
  rw [compileNoisyQEC,compile_rounding_invariant,compile_sound,body,append]
  rw [w i (by simp [hi])]
  simp only [List.getElem?_map,List.getElem?_range,hi,Option.map_some,Option.getD_some]
  apply congrArg bv
  apply tweak_ok _ _ hs
  intro j hj
  exact (delay_ok (p c) t a _ (by unfold p sb; omega)).trans (ha j hj)

theorem safe_layers (c : Code) (a : Bank) (f : Format)
    (ls rs : List Layer) (h : compileNoisyQEC c = ls ++ rs) (t i : Nat) :
    Safe (circuit ls a t i) ∧ (circuit ls a t i).ev (rnd f) = (circuit ls a t i).ev id :=
  ⟨every_layer_safe (body c) a ls rs h t i,layer_rounding (body c) a ls rs h f t i⟩

theorem ternary (c : Code) (w : Int) (hw : w ∈ codes (compileNoisyQEC c)) :
    w ∈ ([-2,0,2] : List Int) ∧ E2M1 w ∧ w%2=0 := compile_wf (body c) w hw

theorem packed (c : Code) :
    let net := compileNoisyQEC c
    boot (net.map routing) (packAll (codes net)) = some net := packed_boot (body c)
end NoisySurfaceCodeNVFP4

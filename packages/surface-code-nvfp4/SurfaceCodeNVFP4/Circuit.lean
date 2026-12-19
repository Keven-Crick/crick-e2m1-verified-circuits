module
public import SurfaceCodeNVFP4.Spec
@[expose] public section
namespace SurfaceCodeNVFP4
theorem clause_ok (c : Code) (l : List Nat) (hl : ∀ i ∈ l, i < m c) (x : Nat)
    (s : List Bool) (j : Nat) (hj : j < c.rows.length) (a : Seq)
    (ha : ∀ i, i < p c → a i = source c x s i) :
    val (sb c) a (clauseF l (m c+j)) =
      (l.foldr (fun i z => x.testBit i ^^ z) false ^^ s[j]?.getD false) := by
  induction l with
  | nil =>
    have u : m c+j < p c := by unfold p; omega
    simp [clauseF,val,ha _ u,source,show ¬m c+j < m c by omega, show m c+j < sb c by unfold sb; omega]
  | cons i l ih =>
    have u := hl i (by simp)
    have w : i < p c := by unfold p; omega
    change val _ _ (.join true (.var i) (clauseF l _)) = _
    simp [val,ih (fun t ht => hl t (by simp [ht])),ha _ w,source,u,
      show i < sb c by unfold sb; omega]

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
      (by simp [cb,hs]) ha).mp hu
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
      (by simp [cb,hs]) ha).mpr eq

theorem out_ok (c : Code) (s : List Bool) (hs : s.length = c.rows.length) (a : Seq)
    (ha : ∀ i, i < s.length → a (sb c+i) = s[i]?.getD false) (i : Nat) :
    val (cb c) a (outF c i) = (choose c s).testBit i := by
  have comb (l : List Nat) (hl : ∀ j ∈ l, j < c.rows.length) :
      val (cb c) a (comboF c i l) = (combo c s l).testBit i := by
    induction l with
    | nil => simp [comboF,combo,val]
    | cons j l ih =>
      have hj := hl j (by simp)
      have h := ih (fun k hk => hl k (by simp [hk]))
      simp only [comboF,combo,List.foldr_cons,Nat.testBit_xor] at *
      cases e : (c.dual[j]?.getD 0).testBit i <;> cases b : s[j]?.getD false <;>
        simp [e,val,show sb c+j < cb c by unfold cb; omega,ha j (by omega),b,h]
  rw [outF,val,tweak_ok c s hs a ha,comb _ (by simp),choose,Nat.testBit_xor]
  rfl

theorem circuit_ok (c : Code) (a : Bank) (t x : Nat) (s : List Bool) (h : Input c a t x s) :
    let y := eval (body c) a
    let z := signal c x s
    (∀ j, j < c.rows.length → y (sb c+j) (t+1) = z[j]?.getD false) ∧
    ∀ i, i < m c → y (cb c+i) (t+1) = (choose c z).testBit i := by
  let u := eval (delay (p c)) a
  let v := eval (block (sb c) (sb c) (synFs c)) u
  let y := eval (block (cb c) (cb c) ((List.range (m c)).map (outF c))) v
  let z := signal c x s
  have hz : z.length = c.rows.length := by simp [z,signal]
  have hu : ∀ i, i < p c → u i (t+1) = source c x s i :=
    fun i hi => (delay_ok (p c) t a i hi).trans (h i hi)
  have hv (j) (hj : j < c.rows.length) : v (sb c+j) (t+1) = z[j]?.getD false := by
    have eq := (block_ok (synFs c) (sb c) (sb c) (t+1) u (fun i => u i (t+1))
      (fun _ _ => rfl) (by omega)).2 j (by simp [synFs,hj])
    dsimp only [v,z]
    rw [eq]
    simp [synFs,signal,hj]
    exact clause_ok c _ (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1) x s j hj _ hu
  obtain ⟨k,w⟩ := block_ok ((List.range (m c)).map (outF c)) (cb c) (cb c) (t+1) v
    (fun i => v i (t+1)) (fun _ _ => rfl) (by omega)
  simp only [body,append]
  constructor
  · intro j hj
    exact (congrFun (k (sb c+j) (by unfold cb; omega)) (t+1)).trans (hv j hj)
  · intro i hi
    change y (cb c+i) (t+1) = _
    dsimp only [y]
    rw [w i (by simp [hi])]
    simp only [List.getElem?_map,List.getElem?_range,hi,Option.map_some,Option.getD_some]
    exact out_ok c z hz _ (fun j hj => hv j (by omega)) i
end SurfaceCodeNVFP4

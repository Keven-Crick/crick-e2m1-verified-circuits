module
public import SurfaceCodeNVFP4.Circuit
@[expose] public section
namespace SurfaceCodeNVFP4

theorem sym_xor (c : Code) (g e f : Nat) :
    sym c g (e ^^^ f) = (sym c g e ^^ sym c g f) := by
  unfold sym
  induction taps c g with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih,Nat.testBit_xor,List.foldr_cons,List.foldr_cons]
    have h (a b u v : Bool) : ((a ^^ b) ^^ (u ^^ v)) = ((a ^^ u) ^^ (b ^^ v)) := by
      cases a <;> cases b <;> cases u <;> cases v <;> decide
    exact h _ _ _ _

theorem found_eq (c : Code) (s : List Bool) (e : Nat) (h : hit c s = some e) :
    choose c s = e := by
  simp [choose,tweak,h,Nat.xor_assoc]
theorem chosen (c : Code) (e : Nat) (he : e ∈ IE c) :
    corr c e ∈ IE c ∧ syn c (corr c e) = syn c e := by
  unfold corr
  cases hh : (IE c).find? (fun u => syn c u == syn c e) with
  | none => exact False.elim ((List.find?_eq_none.mp hh e he) (by simp))
  | some v =>
    have h := List.find?_some hh
    rw [found_eq c _ _ hh]
    exact ⟨List.mem_of_find?_eq_some hh, by simpa using h⟩

theorem residual (c : Code) (e f : Nat) :
    syn c e = syn c f ↔ ∀ g ∈ c.rows, sym c g (e ^^^ f) = false := by
  unfold syn

  simp only [sym_xor]
  have H (x y : Bool) : (x ^^ y) = false ↔ x = y := by cases x <;> cases y <;> decide
  simp only [H]
  induction c.rows with
  | nil => simp
  | cons a l ih => simp [ih]

theorem correctD3 (c : Code) (hd : D3 c) : QValid c := by
  intro e he
  obtain ⟨h,g⟩ := chosen c e he
  exact hd e he _ h ((residual c _ _).mp g.symm)

theorem uniqueD3 (c : Code) (hd : Distinct c) : D3 c := by
  intro e he f hf hg
  rw [hd e he f hf ((residual c e f).mpr hg),Nat.xor_self]
  exact .zero

theorem sig_raw (c : Code) (x : Nat) : signal c x [] = syn c x := by
  apply List.ext_getElem
  · simp [signal,syn]
  intro j h _
  simp [signal] at h
  simp [signal,syn,h]

theorem sig_measured (c : Code) (s : List Bool) (hs : s.length = c.rows.length) :
    signal c 0 s = s := by
  have z (g : Nat) : sym c g 0 = false := by
    unfold sym
    induction taps c g <;> simp_all
  apply List.ext_getElem
  · simp [signal,hs]
  intro j _ hj
  simp [signal,z,hj]

theorem compileQEC_wf (c : Code) (w : Int) (h : w ∈ codes (compileQEC c)) :
    w ∈ ([-2,0,2] : List Int) ∧ E2M1 w ∧ w%2=0 := by
  exact compile_wf (body c) w h

theorem compileQEC_boot (c : Code) :
    let net := compileQEC c
    boot (net.map routing) (packAll (codes net)) = some net := by
  exact packed_boot (body c)

theorem compileQEC_rounding_invariant (c : Code) (a : Bank) (f : Format)
    (ls rs : E2M1Network) (h : compileQEC c = ls ++ rs) (t i : Nat) :
    Safe (circuit ls a t i) ∧ (circuit ls a t i).ev (rnd f) = (circuit ls a t i).ev id := by
  exact ⟨every_layer_safe (body c) a ls rs h t i,layer_rounding (body c) a ls rs h f t i⟩

theorem execute (c : Code) (f : Format) (a : Bank) (t x : Nat) (s : List Bool)
    (h : Input c a t x s) :
    (∀ j, j < c.rows.length → run (rnd f) (compileQEC c) a (sb c+j) (t+1) =
       bv ((signal c x s)[j]?.getD false)) ∧ Reads c f a t (choose c (signal c x s)) := by
  obtain ⟨q,r⟩ := circuit_ok c a t x s h
  constructor
  · intro j hj
    rw [compileQEC,compile_rounding_invariant,compile_sound,q j hj]
  intro i hi
  rw [compileQEC,compile_rounding_invariant,compile_sound,r i hi]

theorem compileQEC_syndrome_exact (c : Code) (f : Format) (a : Bank) (t x : Nat)
    (h : Input c a t x []) :
    (∀ j, j < c.rows.length → run (rnd f) (compileQEC c) a (sb c+j) (t+1) =
      bv ((syn c x)[j]?.getD false)) ∧ Reads c f a t (corr c x) := by
  simpa only [sig_raw,corr] using execute c f a t x [] h

theorem measured_exact (c : Code) (f : Format) (a : Bank) (t : Nat) (s : List Bool)
    (hs : s.length = c.rows.length) (h : Input c a t 0 s) :
    Reads c f a t (choose c s) := by
  simpa only [sig_measured c s hs] using (execute c f a t 0 s h).2

theorem compileQEC_recovers_all_d3 (c : Code) (hd : D3 c) : Recovers c := by
  intro f a t e he h
  exact ⟨corr c e,(compileQEC_syndrome_exact c f a t e h).2,correctD3 c hd e he⟩

theorem measured_recovery (c : Code) (hd : D3 c) (f : Format) (a : Bank) (t e : Nat)
    (he : e ∈ IE c) (h : Input c a t 0 (syn c e)) :
    ∃ v, Reads c f a t v ∧ Span c (e ^^^ v) := by
  exact ⟨corr c e,measured_exact c f a t (syn c e) (by simp [syn]) h,correctD3 c hd e he⟩

theorem unique_recovery (c : Code) (hd : Distinct c) (f : Format) (a : Bank) (t e : Nat)
    (he : e ∈ IE c) (h : Input c a t e []) : Reads c f a t e := by
  have k := (compileQEC_syndrome_exact c f a t e h).2
  obtain ⟨u,v⟩ := chosen c e he
  rwa [hd _ u e he v] at k

theorem comm_preserved (c : Code) (l v : Nat) (hc : ∀ g ∈ c.rows, sym c l g = false)
    (hv : Span c v) : sym c l v = false := by
  induction hv with
  | zero => unfold sym; induction taps c l <;> simp_all
  | add h _ ih => rw [sym_xor,hc _ h,ih]; rfl
end SurfaceCodeNVFP4

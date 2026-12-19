module
public import SurfaceCodeNVFP4.Codes
@[expose] public section
namespace SurfaceCodeNVFP4
theorem unit_syn (c : Code) (hc : sectionOK c = true) (i j : Nat)
    (hi : i < c.rows.length) (hj : j < c.rows.length) :
    sym c c.rows[j] (c.dual[i]?.getD 0) = (i == j) := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  have v := congrArg (fun s : List Bool => s[j]?) (beq_iff_eq.mp h)
  simpa [syn,hj] using v

theorem combo_syn (c : Code) (hc : sectionOK c = true) (s : List Bool)
    (l : List Nat) (hl : ∀ i ∈ l, i < c.rows.length) (nd : l.Nodup)
    (j : Nat) (hj : j < c.rows.length) :
    sym c c.rows[j] (combo c s l) = if j ∈ l then s[j]?.getD false else false := by
  have zero : sym c c.rows[j] 0 = false := by
    unfold sym
    induction taps c c.rows[j] <;> simp_all
  induction l with
  | nil => simp [combo,zero]
  | cons i l ih =>
    have hi := hl i (by simp)
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    have h := ih (fun k hk => hl k (by simp [hk])) nl
    simp only [combo,List.foldr_cons,sym_xor] at h ⊢
    rw [h]
    by_cases e : i = j
    · subst i
      cases w : s[j]?.getD false <;> simp [zero,ni,unit_syn c hc j j hj hj]
    cases w : s[i]?.getD false <;> simp [zero,unit_syn c hc i j hi hj,show (i == j) = false by simp [e],Ne.symm e]

theorem complete (c : Code) (hc : sectionOK c = true) (s : List Bool)
    (hs : s.length = c.rows.length) : syn c (choose c s) = s := by
  cases he : hit c s with
  | some e =>
    rw [found_eq c s e he]
    unfold hit at he
    simpa using List.find?_some he
  | none =>
    simp only [choose,tweak,he,Option.map_none,Option.getD_none,Nat.zero_xor]
    apply List.ext_getElem
    · simp [syn,hs]
    intro j _ hj
    have u := combo_syn c hc s (List.range c.rows.length) (by simp) List.nodup_range j (by omega)
    simpa [syn,base,show j < c.rows.length by omega,hj] using u

def AllSigns (c : Code) := ∀ f a t s, List.length s = c.rows.length → Input c a t 0 s →
  ∃ v, Reads c f a t v ∧ syn c v = s
theorem measured_all (c : Code) (hc : sectionOK c = true) : AllSigns c := by
  intro f a t s hs h
  exact ⟨choose c s,measured_exact c f a t s hs h,complete c hc s hs⟩
theorem frame_all (c : Code) (hc : sectionOK c = true) (f : Format) (a : Bank) (t x : Nat)
    (h : Input c a t x []) : ∃ v, Reads c f a t v ∧ ∀ g ∈ c.rows, sym c g (x ^^^ v) = false := by
  exact ⟨corr c x,(compileQEC_syndrome_exact c f a t x h).2,(residual c x _).mp
    (complete c hc (syn c x) (by simp [syn])).symm⟩
set_option maxHeartbeats 8000000
theorem all_four : AllSigns surface ∧ AllSigns perfect ∧ AllSigns steane ∧ AllSigns hamming := by
  exact ⟨measured_all _ (by decide +kernel),measured_all _ (by decide +kernel),
    measured_all _ (by decide +kernel),measured_all _ (by decide +kernel)⟩
theorem input_exists (c : Code) (t x : Nat) (s : List Bool) : ∃ a, Input c a t x s := by
  exact ⟨fun i _ => source c x s i,fun _ _ => rfl⟩
theorem surface_measured_logical (f : Format) (a : Bank) (t e : Nat)
    (he : e ∈ IE surface) (h : Input surface a t 0 (syn surface e)) :
    ∃ v, Reads surface f a t v ∧ Span surface (e ^^^ v) ∧
      sym surface 4161 (e ^^^ v) = false ∧ sym surface 42 (e ^^^ v) = false := by
  obtain ⟨v,r,s⟩ := measured_recovery surface surface_d3 f a t e he h
  exact ⟨v,r,s,comm_preserved surface 4161 _ (by decide +kernel) s,
    comm_preserved surface 42 _ (by decide +kernel) s⟩
end SurfaceCodeNVFP4

module
public import SurfaceCodeNVFP4.Staged
public import SurfaceCodeNVFP4.Total
@[expose] public section
namespace SurfaceCodeNVFP4.Shallow
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def run8 (c : Code) (f : Format) (e : Nat) (s : List Bool) (i : Nat) :=
  (bindInput (source c e s) (assembled c i)).ev (rnd f)
def Corrects (c : Code) (f : Format) (e : Nat) (s : List Bool) (r : Nat) :=
  ∀ i, i<m c → run8 c f e s (c.rows.length+i) = bv (r.testBit i)

theorem compileShallowQEC_wf (c : Code) (h : Fits c) (i : Nat) :
    Ternary (assembled c i) := by
  rw [staged_exact]; exact (shallowV c h 0 [] i).wf

theorem compileShallowQEC_range (c : Code) (h : Fits c) (e : Nat) (s : List Bool) (i : Nat) :
    Safe (bindInput (source c e s) (assembled c i)) := by
  rw [staged_exact];exact (shallowV c h e s i).ok

theorem compileShallowQEC_depth_bound (c : Code) (h : Fits c) (i : Nat) :
    depth (assembled c i) ≤ 8 := by
  rw [staged_exact];exact (shallowV c h 0 [] i).ht

theorem compileShallowQEC_exact (c : Code) (h : Fits c) (f : Format)
    (e : Nat) (s : List Bool) (i : Nat) :
    run8 c f e s i = bv (field c i (signal c e s)) := by
  unfold run8
  rw [stable _ (fixes_two f) _ (compileShallowQEC_range c h e s i),staged_exact]
  exact (shallowV c h e s i).eq

theorem output8 (c : Code) (h : Fits c) (f : Format) (e : Nat) (s : List Bool) :
    Corrects c f e s (choose c (signal c e s)) := by
  intro i _
  rw [compileShallowQEC_exact c h]
  simp [field,show ¬ c.rows.length+i<c.rows.length by omega]

theorem compileShallowQEC_recovers_all_d3 (c : Code) (h : Fits c) (hd : D3 c)
    (f : Format) (e : Nat) (he : e ∈ IE c) :
    Corrects c f e [] (corr c e) ∧ Corrects c f 0 (syn c e) (corr c e) ∧
    Span c (e ^^^ corr c e) := by
  exact ⟨by simpa only [sig_raw,corr] using output8 c h f e [],
    by simpa only [sig_measured c _ (show (syn c e).length = c.rows.length by simp [syn]),corr]
      using output8 c h f 0 (syn c e),correctD3 c hd e he⟩

theorem all_signs (c : Code) (h : Fits c) (hs : sectionOK c = true)
    (f : Format) (s : List Bool) (len : s.length=c.rows.length) :
    Corrects c f 0 s (choose c s) ∧ syn c (choose c s) = s :=
  ⟨by simpa only [sig_measured c _ len] using output8 c h f 0 s,complete c hs s len⟩

def Certified (c : Code) : Prop :=
  (∀ i, Ternary (assembled c i) ∧ depth (assembled c i) ≤ 8) ∧
  (∀ f e s i, Safe (bindInput (source c e s) (assembled c i)) ∧
       run8 c f e s i = bv (field c i (signal c e s))) ∧
  (∀ f e, e ∈ IE c → Corrects c f e [] (corr c e) ∧
      Corrects c f 0 (syn c e) (corr c e) ∧ Span c (e ^^^ corr c e)) ∧
  (∀ f s, List.length s=c.rows.length →
       Corrects c f 0 s (choose c s) ∧ syn c (choose c s) = s)

theorem cert (c : Code) (h : Fits c) (hd : D3 c) (hs : sectionOK c = true) : Certified c :=
  ⟨fun i => ⟨compileShallowQEC_wf c h i,compileShallowQEC_depth_bound c h i⟩,
    fun f e s i => ⟨compileShallowQEC_range c h e s i,compileShallowQEC_exact c h f e s i⟩,
    compileShallowQEC_recovers_all_d3 c h hd,all_signs c h hs⟩

theorem allFour : Certified surface ∧ Certified perfect ∧ Certified steane ∧ Certified hamming :=
  ⟨cert surface (by decide +kernel) surface_d3 (by decide +kernel),
   cert perfect (by decide +kernel) (uniqueD3 _ perfect_unique) (by decide +kernel),
   cert steane (by decide +kernel) (uniqueD3 _ steane_unique) (by decide +kernel),
   cert hamming (by decide +kernel) (uniqueD3 _ hamming_unique) (by decide +kernel)⟩

-- An ideal measured syndrome is already available. No frame is consumed.
def fromSigns (c : Code) (i : Nat) :=
  splice (detectorStage c) (outputStage c i)
def run4 (c : Code) (f : Format) (s : List Bool) (i : Nat) :=
  (bindInput (bit s) (fromSigns c i)).ev (rnd f)
theorem fourV (c : Code) (h : Fits c) (s : List Bool)
    (hs : s.length = c.rows.length) (i : Nat) :
    V (bit s) 4 (fromSigns c i) (bv (field c i s)) := by
  have eq : fromSigns c i = project c i (detector (fun j => .lit j)) := by
    unfold fromSigns outputStage project
    rw [splice]
    congr 1
    apply linkReduce
    intro w hw
    by_cases b : field c i w
    · simp only [b,↓reduceIte,splice,Int.toNat_natCast,detectorStage,← hw,(index_ok w).2]
    · simp [b,splice]
  have hy (j : Nat) : V (bit s) 0 (.lit j) (bv (bit s j)) := by
    constructor <;> simp [Ternary,depth,bindInput,Safe,E.ev,bitSmall]
  have r := uniqueSum (x:=bit s) (d:=3) c.rows.length s hs
    (fun w => if field c i w then detector (fun j => .lit j) w else .wt 0)
    (field c i s) (by
      intro w hw
      have k := detV _ s hy w (hw.trans hs.symm) (hs ▸ h.1)
      by_cases e : s=w
      · subst w;cases field c i s <;> simp <;> first | exact zV _ _ | simpa using k
      · have nq : (s == w) = false := by simp [e]
        rw [nq] at k ⊢
        cases field c i w <;> simp <;> first | exact zV _ _ | exact k)
  have hrel (z : Bool) : rel (bv z) = bv z := by cases z <;> decide
  rw [eq]
  simpa only [project,hrel] using rectV r (by rw [hrel];apply bitSmall)

def Direct (c : Code) : Prop :=
  (∀ f s i, List.length s = c.rows.length →
      Ternary (fromSigns c i) ∧ depth (fromSigns c i) ≤ 4 ∧
      Safe (bindInput (bit s) (fromSigns c i)) ∧
      run4 c f s i = run8 c f 0 s i) ∧
  (∀ f e, e ∈ IE c → Span c (e ^^^ corr c e) ∧
    ∀ i, i < m c → run4 c f (syn c e) (c.rows.length+i) = bv ((corr c e).testBit i))

theorem sign_only (c : Code) (h : Fits c) (hd : D3 c) : Direct c := by
  have identical (f : Format) (s : List Bool) (i : Nat) (hs : s.length = c.rows.length) :
      run4 c f s i = run8 c f 0 s i := by
    have r := fourV c h s hs i
    rw [compileShallowQEC_exact c h, sig_measured c s hs, run4, stable _ (fixes_two f) _ r.ok]
    exact r.eq
  constructor
  · intro f s i hs
    have r := fourV c h s hs i
    exact ⟨r.wf,r.ht,r.ok,identical f s i hs⟩
  · intro f e he
    refine ⟨correctD3 c hd e he,?_⟩
    intro i hi
    rw [identical f _ _ (by simp [syn])]
    exact (compileShallowQEC_recovers_all_d3 c h hd f e he).2.1 i hi

theorem allDirect : Direct surface ∧ Direct perfect ∧ Direct steane ∧ Direct hamming :=
  ⟨sign_only surface (by decide +kernel) surface_d3,
   sign_only perfect (by decide +kernel) (uniqueD3 _ perfect_unique),
   sign_only steane (by decide +kernel) (uniqueD3 _ steane_unique),
   sign_only hamming (by decide +kernel) (uniqueD3 _ hamming_unique)⟩
end SurfaceCodeNVFP4.Shallow

module
public import NoisySurfaceCodeNVFP4.Dense
@[expose] public section
namespace NoisySurfaceCodeNVFP4
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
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

theorem comm_preserved (c : Code) (l v : Nat) (hc : ∀ g ∈ c.rows, sym c l g = false)
    (hv : Span c v) : sym c l v = false := by
  induction hv with
  | zero => unfold sym; induction taps c l <;> simp_all
  | add h _ ih => rw [sym_xor,hc _ h,ih]; rfl

theorem combine {c : Code} {x y : Nat} (a : Span c x) (b : Span c y) : Span c (x ^^^ y) := by
  induction a with
  | zero => simpa
  | add h _ ih => rw [Nat.xor_assoc]; exact .add h ih

theorem obstruction {c d : Code} (e j : Nat) (he : legal c (.data 2 e)) (hj : legal c (.flip 2 j))
    (h : history c d (.data 2 e) = history c d (.flip 2 j)) (hn : ¬ Span c e) :
    ¬ ∃ dec, Solves c d dec := by
  rintro ⟨dec,hdec⟩
  have a := hdec _ he
  have b := hdec _ hj
  rw [h] at a
  apply hn
  simpa [finalE,Nat.xor_assoc] using combine a b

theorem surface_impossible : ¬ ∃ dec, Solves surface surface dec := by
  apply obstruction 1 2 (by unfold legal; decide) (by unfold legal; decide) (by decide +kernel)
  intro h
  have z := comm_preserved surface 130 _ (by decide +kernel) h
  contradiction
theorem steane_impossible : ¬ ∃ dec, Solves steane steane dec := by
  apply obstruction 1 0 (by unfold legal; decide) (by unfold legal; decide) (by decide +kernel)
  intro h
  have z := comm_preserved steane 8738 _ (by decide +kernel) h
  contradiction

def cross (c : Code) (v : Nat) := (List.range c.rows.length).foldr
  (fun j a => if v.testBit j then c.rows[j]?.getD 0 ^^^ a else a) 0

theorem cross_ok (c : Code) (v : Nat) : Span c (cross c v) := by
  unfold cross
  generalize h : List.range c.rows.length = l
  have hl : ∀ j ∈ l, j < c.rows.length := by simp [← h]
  clear h
  induction l with
  | nil => exact .zero
  | cons i l ih =>
    have hi := hl i (by simp)
    have q := ih (fun j hj => hl j (by simp [hj]))
    rw [List.foldr_cons]
    split
    · simp only [hi,List.getElem?_eq_getElem, Option.getD_some]
      exact .add (List.getElem_mem _) q
    exact q

theorem transport {c d : Code} (vs : List Nat) (h : c.rows = vs.map (cross d))
    {e : Nat} (he : Span c e) : Span d e := by
  induction he with
  | zero => exact .zero
  | add hm _ ih =>
    rw [h] at hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact combine (cross_ok _ _) ih

theorem patch_basis : Same surface patch := by
  refine ⟨rfl,rfl,fun _ => ⟨transport [1,2,223,99,4,8,16,255] ?_,transport [1,2,16,32,64,132,143,248] ?_⟩⟩ <;> decide +kernel
theorem seven_basis : Same steane seven := by
  refine ⟨rfl,rfl,fun _ => ⟨transport [59,1,14,2,63,16] ?_,transport [2,8,17,29,32,54] ?_⟩⟩ <;> decide +kernel

def check (c d : Code) :=
  ((IE c).all fun e =>
     let v := tweak d (syn d e)
     (IE c).contains v && (e == v || c.rows.contains (e ^^^ v))) &&
  ((List.range c.rows.length).all fun j => tweak d (single d j) == 0)

theorem final_ok (c d : Code) (hc : check c d = true) (u : Fault) (h : legal c u) :
    let v := tweak d (roundBits d 2 u)
    v ∈ IE c ∧ Span c (finalE u ^^^ v) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hc
  have normal (e : Nat) (he : e ∈ IE c) :
      tweak d (syn d e) ∈ IE c ∧ Span c (e ^^^ tweak d (syn d e)) := by
    have w := List.all_eq_true.mp a e he
    simp only [Bool.and_eq_true, List.contains_iff_mem,Bool.or_eq_true, beq_iff_eq] at w
    refine ⟨w.1,?_⟩
    rcases w.2 with hh|hh
    · rw [← hh,Nat.xor_self]; exact .zero
    simpa using Span.add hh (Span.zero (c:=c))
  cases u with
  | quiet => exact normal 0 (by simp [IE])
  | data r e =>
    have q : r ≤ (2 : Fin 3) := by omega
    simpa only [roundBits,q,ite_true,finalE] using normal e h.1
  | flip r j =>
    have eq := List.all_eq_true.mp b j (List.mem_range.mpr h)
    have he : tweak d (single d j) = 0 := by simpa using eq
    by_cases z : (2 : Fin 3) = r
    · simp [roundBits,z,he,finalE,IE,Span.zero]
    simpa only [roundBits,z,ite_false,finalE] using normal 0 (by simp [IE])

theorem len_round (c : Code) (t : Fin 3) (u : Fault) : (roundBits c t u).length = c.rows.length := by
  cases u <;> simp [roundBits,syn,single] <;> split <;> simp

theorem full (c d : Code) (hcd : Same c d) (hc : check c d = true) :
    Solves c d (fun s => tweak d (s.drop (sb d))) ∧ Recovers c d := by
  have w (u) : (roundBits c 0 u ++ roundBits c 1 u).length = sb d := by
    simp [len_round,sb,hcd.2.1]; omega
  constructor
  · intro u hu
    simp only [history,← w u,List.drop_left]
    exact (final_ok _ _ hc u hu).2
  intro u hu f a t ha
  obtain ⟨q,r⟩ := final_ok _ _ hc u hu
  refine ⟨_,compiled_exact _ _ _ _ _ (len_round d 2 u) ?_,q,r⟩
  intro i hi
  rw [len_round] at hi
  rw [ha _ (by unfold sb p; omega),history,List.getElem?_append_right (by rw [w]; omega),w,Nat.add_sub_cancel_left]

theorem patch_recovers : Solves surface patch (fun s => tweak patch (s.drop (sb patch))) ∧
    Recovers surface patch := full surface patch patch_basis (by decide +kernel)
theorem seven_recovers : Solves steane seven (fun s => tweak seven (s.drop (sb seven))) ∧
    Recovers steane seven := full steane seven seven_basis (by decide +kernel)

theorem common_correction (c d : Code) (dec : List Bool → Nat) (h : Solves c d dec)
    (u v : Fault) (hu : legal c u) (hv : legal c v) (eq : history c d u = history c d v) :
    Span c (finalE u ^^^ finalE v) := by
  have a := h u hu
  rw [eq] at a
  have b := h v hv
  rw [Nat.xor_comm (finalE v)] at b
  have r := combine a b
  rw [Nat.xor_assoc,← Nat.xor_assoc (dec _),Nat.xor_self,Nat.zero_xor] at r
  exact r

theorem exists_input (c : Code) (s : List Bool) (t : Nat) : ∃ a, ModelInput c a t s :=
  ⟨fun i _ => s[i]?.getD false,fun _ _ => rfl⟩

theorem six_products : six.rows.length = 6 ∧ ∀ g ∈ six.rows, Span surface g := by
  refine ⟨rfl,?_⟩
  have e : six.rows = [1,46,48,77,148,214].map (cross surface) := by decide +kernel
  intro g hg
  rw [e] at hg
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
  exact cross_ok _ _

theorem six_recovers : compactOK := by
  have hc : check surface six = true := by decide +kernel
  intro u hu f a t ha
  have h : legal surface u := by
    cases u with
    | quiet => trivial
    | data _ _ => exact hu
    | flip r j =>
      change j < 6 at hu
      change j < 8
      omega
  obtain ⟨q,r⟩ := final_ok _ _ hc u h
  refine ⟨_,compiled_exact _ _ _ _ _ (len_round six 2 u) ?_,q,r⟩
  intro i hi
  have w : (roundBits six 0 u ++ roundBits six 1 u).length = sb six := by
    rw [List.length_append,len_round,len_round]; rfl
  rw [len_round] at hi
  rw [ha _ (by unfold sb p; omega),history,List.getElem?_append_right (by rw [w]; omega),w,Nat.add_sub_cancel_left]

def cover (c : Code) (w : List (Nat × Nat)) := w.length == 64 &&
  (List.range 64).all fun i =>
    let z := w[i]?.getD (0,0)
    (IE c).contains z.1 && (IE c).contains z.2 && (word c z.1 ^^^ word c z.2) == i

theorem xor_zero (x y : Nat) (h : x ^^^ y = 0) : x = y := by
  have a := congrArg (fun z => z ^^^ y) h
  simpa [Nat.xor_assoc] using a

theorem rank_six (c : Code) (hc : central c) (w : List (Nat × Nat)) (hw : cover c w = true)
    (F : Nat → Nat) (r : Nat) (hl : LinearRead F)
    (hb : ∀ i, i < 64 → F i < 2^r) (h : CanRead c F) : 6 ≤ r := by
  obtain ⟨dec,hd⟩ := h
  have inj (x y : Nat) (hx : x < 64) (hy : y < 64) (e : F x = F y) : x = y := by
    let j := x ^^^ y
    have hj : j < 64 := Nat.xor_lt_two_pow (n:=6) hx hy
    have u := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hw).2 j (List.mem_range.mpr hj)
    let p := w[j]?.getD (0,0)
    have hv : (p.1 ∈ IE c ∧ p.2 ∈ IE c) ∧ (word c p.1 ^^^ word c p.2) = j := by
      simpa only [p,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] using u
    have same : F (word c p.1) = F (word c p.2) := by
      apply xor_zero
      rw [← hl,hv.2,show j=x ^^^ y by rfl,hl,e,Nat.xor_self]
    have a := hd p.1 hv.1.1
    have b := hd p.2 hv.1.2
    rw [same] at a
    rw [Nat.xor_comm p.2] at b
    have z := combine a b
    rw [Nat.xor_assoc,← Nat.xor_assoc (dec _),Nat.xor_self,Nat.zero_xor] at z
    have eq : syn c p.1 = syn c p.2 := by
      apply List.map_congr_left
      intro g hg
      have h0 := comm_preserved c g _ (hc g hg) z
      rw [sym_xor] at h0
      change sym c g p.1 = sym c g p.2
      cases h₁ : sym c g p.1 <;> cases h₂ : sym c g p.2 <;> simp_all only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.true_eq_false]
    apply xor_zero
    change j = 0
    rw [← hv.2,word,word,eq,Nat.xor_self]
  have nd : ((List.range 64).map F).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro x y hx hy hxy bad
    exact hxy (inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) bad)
  have le := nd.length_le_of_subset (l₂:=List.range (2^r)) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hb i (List.mem_range.mp hi)))
  simp only [List.length_map,List.length_range] at le
  by_cases a : 6 ≤ r
  · exact a
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem surface_minimum (F : Nat → Nat) (r : Nat) (hl : LinearRead F)
    (hb : ∀ i, i < 64 → F i < 2^r) (h : CanRead surface F) : 6 ≤ r := by
  apply rank_six surface (by unfold central; decide +kernel) [(196608, 196608), (196608, 3072), (49152, 32768), (16384, 16), (16384, 64), (256, 64), (16384, 1), (256, 1), (196608, 131072), (131072, 3072), (65536, 16384), (65536, 256), (65536, 1), (1024, 1), (65536, 64), (1024, 64), (131072, 512), (128, 16), (16384, 128), (131072, 768), (16384, 192), (256, 192), (16384, 3), (256, 3), (196608, 512), (3072, 512), (3072, 768), (196608, 768), (65536, 3), (1024, 3), (65536, 192), (1024, 192), (196608, 65536), (196608, 1024), (131072, 16384), (131072, 256), (131072, 1), (768, 192), (131072, 64), (768, 3), (196608, 0), (196608, 16), (196608, 16384), (196608, 256), (196608, 1), (3072, 1), (196608, 64), (3072, 64), (131072, 128), (16384, 768), (16384, 512), (768, 0), (131072, 3), (768, 64), (131072, 192), (768, 1), (196608, 128), (3072, 128), (1024, 768), (65536, 768), (196608, 3), (3072, 3), (196608, 192), (3072, 192)] _ F r hl hb h
  decide +kernel

theorem steane_minimum (F : Nat → Nat) (r : Nat) (hl : LinearRead F)
    (hb : ∀ i, i < 64 → F i < 2^r) (h : CanRead steane F) : 6 ≤ r := by
  apply rank_six steane (by unfold central; decide +kernel) [(12288, 12288), (4096, 1024), (4096, 256), (4096, 64), (4096, 16), (4096, 4), (4096, 1), (12288, 8192), (8192, 2048), (12288, 3072), (32, 12), (48, 8), (512, 192), (768, 128), (8192, 3072), (12288, 2048), (8192, 512), (32, 3), (12288, 768), (48, 2), (2048, 192), (8192, 768), (3072, 128), (12288, 512), (8192, 128), (48, 4), (48, 1), (12288, 192), (8192, 192), (2048, 768), (3072, 512), (12288, 128), (8192, 32), (512, 3), (2048, 12), (8192, 48), (12288, 48), (768, 2), (3072, 8), (12288, 32), (8192, 8), (768, 64), (8192, 12), (2048, 48), (768, 1), (12288, 12), (3072, 32), (12288, 8), (8192, 2), (8192, 3), (3072, 64), (3072, 256), (3072, 4), (3072, 16), (12288, 3), (12288, 2), (12288, 4096), (12288, 1024), (12288, 256), (12288, 64), (12288, 16), (12288, 4), (12288, 1), (12288, 0)] _ F r hl hb h
  decide +kernel
theorem linear_ok (vs : List Nat) (i : Nat) : LinearRead (linearMap vs i) := by
  intro x y
  induction vs generalizing i with
  | nil => simp [linearMap]
  | cons v vs ih =>
    rw [linearMap,Nat.testBit_xor,ih,linearMap,linearMap]
    cases ha : x.testBit i <;> cases hb : y.testBit i <;> simp [Nat.xor_assoc]
    · rw [← Nat.xor_assoc,Nat.xor_comm v (linearMap _ _ x),Nat.xor_assoc]
    · rw [← Nat.xor_assoc (linearMap _ _ _) v,Nat.xor_comm (linearMap _ _ x) v,
         Nat.xor_assoc,← Nat.xor_assoc v v,Nat.xor_self,Nat.zero_xor]
theorem six_bits (vs : List Nat) (h : ∀ v ∈ vs, v < 64) (i x : Nat) :
    linearMap vs i x < 64 := by
  induction vs generalizing i with
  | nil => simp [linearMap]
  | cons v vs ih =>
    rw [linearMap]
    apply Nat.xor_lt_two_pow (n:=6)
    · split
      · exact h _ (by simp)
      · decide
    exact ih (fun z hz => h z (by simp [hz])) _

def unpackSix (x : Nat) := (List.range 6).map (fun j => x.testBit j)
def upperTest (c d : Code) (vs : List Nat) := (IE c).all fun e =>
  let z := sketch vs (word c e)
  let t := tweak d (unpackSix z)
  z == word d e && (e == t || c.rows.contains (e ^^^ t))
theorem upper_ok (c d : Code) (vs : List Nat) (h : ∀ v ∈ vs, v < 64)
    (ht : upperTest c d vs = true) : attains c d vs := by
  refine ⟨linear_ok vs 0,six_bits vs h 0,⟨fun s => tweak d (unpackSix s),?_⟩,?_⟩
  · intro e he
    have b := List.all_eq_true.mp ht e he
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at b
    rcases b.2 with z|z
    · dsimp only; rw [← z,Nat.xor_self]; exact .zero
    simpa using Span.add z (Span.zero (c:=c))
  intro e he
  have b := List.all_eq_true.mp ht e he
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp b).1
theorem patch_six_tight : attains surface six [9,34,58,10,52,6,40,48] := by
  apply upper_ok <;> decide +kernel
theorem steane_six_tight : attains steane seven [12,33,40,10,44,48] := by
  apply upper_ok <;> decide +kernel
end NoisySurfaceCodeNVFP4

module
public import Init
@[expose] public section
namespace Boundary
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000
-- BEGIN DATA
def groups : List (List Nat) := [
  [0, 2, 3, 6, 8, 9, 32, 40, 41, 48, 51, 64, 80, 160, 162, 164, 228, 272, 275, 277, 278, 325, 384, 386, 434, 436, 513, 516, 545, 577, 593, 610, 677, 679, 741, 788, 791, 804, 805, 807, 836],
  [0, 9],
  [0, 9, 32, 41, 99, 144, 277],
  [41, 99, 677],
  [41, 99],
  [41, 99, 677],
  [41, 99],
  [41, 99],
  [32, 41, 144],
  [32, 277],
  [0, 8, 32, 40, 513, 545, 610, 788],
  [8, 40, 164, 513, 610, 788],
  [40, 610],
  [40, 164, 610],
  [40, 610],
  [40, 545, 788],
  [0, 6, 51, 80, 162, 275, 277, 325, 386, 513, 593, 788, 836],
  [386, 836],
  [386, 836],
  [386, 836],
  [386, 836],
  [162, 274, 593],
  [162, 274],
  [6, 51, 80, 131, 138, 170, 275, 593],
  [6, 138],
  [6, 138],
  [51, 131, 138],
  [6, 80, 163, 170, 275],
  [163, 170],
  [0, 2, 3, 5, 6, 48, 51, 64, 96, 160, 162, 164, 228, 272, 278, 384, 386, 434, 436, 513, 516, 577, 596, 609, 677, 679, 741, 788, 791, 804, 805, 807],
  [2, 146, 228, 596],
  [146, 609],
  [146, 596],
  [146, 596],
  [609, 679],
  [609, 679],
  [609, 679],
  [609, 679],
  [3, 10, 35, 42, 64, 85, 96, 278, 577, 609],
  [10, 64],
  [10, 64],
  [3, 10, 35, 42, 85, 147, 278],
  [42, 96, 147],
  [42, 96],
  [42, 96],
  [42, 96],
  [42, 96],
  [85, 147],
  [85, 147],
  [2, 3, 5, 48, 160, 272, 278, 384, 516, 594],
  [48, 384],
  [5, 160, 272],
  [83, 160, 272],
  [48, 136, 168, 272, 436, 516, 594],
  [136, 516],
  [136, 516],
  [136, 516],
  [136, 516],
  [136, 516],
  [168, 516, 804],
  [168, 804]]
def mask : Nat := 5878638344497457885806830806791686762080331933297726390371655901542298419198
-- END DATA
def Linear (f : Nat → Nat) := ∀ i j, f (i ^^^ j) = (f i ^^^ f j)
def Valid (f : Nat → Nat) := ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, f (a % 256) = f (b % 256) → a = b
def forbidden := groups.flatMap fun g => g.flatMap fun a =>
  (g.filter (fun b => b != a)).map (fun b => a % 256 ^^^ b % 256)
def bits (l : List Nat) := l.foldl (fun z i => z ||| (1 <<< i)) 0
theorem bit_mem (l : List Nat) (x : Nat) :
    (bits l).testBit x = true ↔ x ∈ l := by
  have go (s : Nat) : (l.foldl (fun z i => z ||| (1 <<< i)) s).testBit x = true ↔ s.testBit x = true ∨ x ∈ l := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,ih,Nat.testBit_or]
      simp [Nat.testBit_shiftLeft]
      grind
  simpa [bits] using go 0

theorem computed : bits forbidden = mask := by decide +kernel
def H := (List.range 256).filter (fun i => !i.testBit 3)
theorem in_mask (x : Nat) (hx : x < 256) (hb : x.testBit 3 = false) (hn : x ≠ 0) :
    mask.testBit x = true := by
  have h : (List.range 256).all (fun v => v == 0 || v.testBit 3 || mask.testBit v) = true := by decide +kernel
  simpa [hb,hn] using List.all_eq_true.mp h x (List.mem_range.mpr hx)
theorem xor_zero (x y : Nat) (h : x ^^^ y = 0) : x = y := by
  have a := congrArg (fun z => z ^^^ y) h
  simpa [Nat.xor_assoc] using a
theorem lower (f : Nat → Nat) (r : Nat) (hl : Linear f) (hr : ∀ i, i < 256 → f i < 2^r)
    (hv : Valid f) : 7 ≤ r := by
  have nd : (H.map f).Nodup := by
    apply List.pairwise_map.mpr
    have nh : H.Nodup := List.nodup_range.filter _
    apply List.Pairwise.imp_of_mem _ nh
    intro x y hx hy ne eq
    simp [H] at hx hy
    have e := in_mask (x ^^^ y) (Nat.xor_lt_two_pow (n:=8) hx.1 hy.1)
      (by rw [Nat.testBit_xor,hx.2,hy.2]; rfl) (fun u => ne (xor_zero _ _ u))
    rw [← computed,bit_mem] at e
    obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp e
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    have q := congrArg f he
    rw [hl,hl,eq,Nat.xor_self] at q
    obtain ⟨hb,nb⟩ := List.mem_filter.mp hb
    have u := hv g hg _ ha _ hb (xor_zero _ _ q)
    simp [u] at nb
  have l := nd.length_le_of_subset (l₂:=List.range (2^r)) (by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mpr (hr _ (List.mem_range.mp (List.mem_filter.mp hi).1)))
  rw [List.length_map,List.length_range,show H.length = 128 by decide +kernel] at l
  by_cases h : 7 ≤ r
  · exact h
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

def compress (x : Nat) := x % 2^7 ^^^ (if x.testBit 7 then 72 else 0)
theorem upper : Linear compress ∧ (∀ i, compress i < 128) ∧ Valid compress := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    unfold compress
    rw [Nat.xor_mod_two_pow,Nat.testBit_xor]
    cases x.testBit 7 <;> cases y.testBit 7 <;> simp
    all_goals first | ac_rfl | (rw [show (x % 128 ^^^ 72 ^^^ (y % 128 ^^^ 72)) = (x % 128 ^^^ y % 128 ^^^ (72 ^^^ 72)) by ac_rfl, Nat.xor_self, Nat.xor_zero])
  · intro i
    apply Nat.xor_lt_two_pow (n:=7) (Nat.mod_lt _ (by decide))
    split <;> decide
  · unfold Valid
    decide +kernel
inductive Query where
  | leaf
  | ask (j : Nat) (zero one : Query)

def answer (j x : Nat) : Bool :=
  if j == 8 then x.testBit 2 ^^ x.testBit 3
  else if j == 9 then x.testBit 6 ^^ x.testBit 7
  else x.testBit j

def verifyTree : Query → List Nat → Nat → Bool
  | .leaf, xs, _ => xs.length ≤ 1
  | .ask j a b, xs, r =>
    decide (j < 10 ∧ 0 < r) &&
    verifyTree a (xs.filter fun x => !(answer j x)) (r-1) &&
    verifyTree b (xs.filter fun x => answer j x) (r-1)

def works (ts : List Query) : Prop :=
  ts.length = groups.length ∧ ((ts.zip groups).all fun p => verifyTree p.1 p.2 6) = true

-- BEGIN TREES
def forest : List Query := [
  (.ask 8 (.ask 0 (.ask 1 (.ask 9 (.ask 4 (.ask 5 .leaf .leaf) (.ask 5 .leaf .leaf)) (.ask 6 (.ask 5 .leaf .leaf) (.ask 4 .leaf .leaf))) (.ask 4 (.ask 5 (.ask 7 .leaf .leaf) (.ask 6 .leaf .leaf)) .leaf)) (.ask 1 (.ask 6 (.ask 5 .leaf .leaf) (.ask 4 .leaf .leaf)) (.ask 4 .leaf (.ask 5 .leaf .leaf)))) (.ask 5 (.ask 4 (.ask 2 (.ask 0 .leaf .leaf) (.ask 6 (.ask 1 .leaf .leaf) (.ask 0 .leaf .leaf))) (.ask 0 (.ask 1 .leaf .leaf) (.ask 1 .leaf .leaf))) (.ask 0 (.ask 4 (.ask 7 (.ask 2 .leaf .leaf) (.ask 6 .leaf .leaf)) .leaf) (.ask 1 (.ask 7 (.ask 2 .leaf .leaf) (.ask 6 .leaf .leaf)) (.ask 7 .leaf .leaf))))),
  (.ask 3 .leaf .leaf),
  (.ask 0 (.ask 5 (.ask 7 .leaf .leaf) .leaf) (.ask 3 (.ask 2 .leaf .leaf) (.ask 5 .leaf .leaf))),
  (.ask 2 (.ask 3 .leaf .leaf) .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 2 (.ask 3 .leaf .leaf) .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 3 (.ask 7 .leaf .leaf) .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 0 (.ask 3 (.ask 5 (.ask 2 .leaf .leaf) (.ask 6 .leaf .leaf)) (.ask 5 .leaf .leaf)) (.ask 5 .leaf .leaf)),
  (.ask 3 (.ask 2 (.ask 6 .leaf .leaf) (.ask 7 .leaf .leaf)) (.ask 5 .leaf .leaf)),
  (.ask 3 .leaf .leaf),
  (.ask 2 (.ask 3 .leaf .leaf) .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 2 (.ask 3 .leaf .leaf) .leaf),
  (.ask 0 (.ask 2 (.ask 7 (.ask 6 .leaf .leaf) (.ask 5 .leaf .leaf)) (.ask 1 (.ask 6 .leaf .leaf) .leaf)) (.ask 1 (.ask 2 (.ask 6 .leaf .leaf) (.ask 6 .leaf .leaf)) (.ask 5 .leaf .leaf))),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 6 (.ask 7 .leaf .leaf) .leaf),
  (.ask 7 .leaf .leaf),
  (.ask 4 (.ask 3 (.ask 2 .leaf .leaf) (.ask 5 .leaf .leaf)) (.ask 6 (.ask 5 .leaf .leaf) (.ask 0 .leaf .leaf))),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 3 (.ask 7 .leaf .leaf) .leaf),
  (.ask 2 (.ask 7 (.ask 6 .leaf .leaf) (.ask 3 .leaf .leaf)) .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 2 (.ask 1 (.ask 6 (.ask 4 (.ask 7 (.ask 0 .leaf .leaf) (.ask 5 .leaf .leaf)) (.ask 5 .leaf .leaf)) (.ask 0 (.ask 5 .leaf .leaf) (.ask 5 .leaf .leaf))) (.ask 4 (.ask 7 (.ask 0 .leaf .leaf) (.ask 5 .leaf .leaf)) (.ask 7 .leaf .leaf))) (.ask 5 (.ask 1 (.ask 4 (.ask 0 .leaf .leaf) (.ask 6 .leaf .leaf)) (.ask 0 (.ask 4 .leaf .leaf) .leaf)) (.ask 6 (.ask 0 (.ask 4 (.ask 7 .leaf .leaf) .leaf) (.ask 1 (.ask 7 .leaf .leaf) (.ask 7 .leaf .leaf))) (.ask 0 .leaf .leaf)))),
  (.ask 2 (.ask 7 .leaf .leaf) (.ask 7 .leaf .leaf)),
  (.ask 6 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 0 (.ask 2 (.ask 3 (.ask 5 .leaf .leaf) (.ask 5 .leaf .leaf)) .leaf) (.ask 2 (.ask 5 (.ask 6 .leaf .leaf) (.ask 6 .leaf .leaf)) .leaf)),
  (.ask 3 .leaf .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 4 (.ask 3 (.ask 5 .leaf .leaf) (.ask 5 .leaf .leaf)) (.ask 2 .leaf (.ask 6 .leaf .leaf))),
  (.ask 3 (.ask 6 .leaf .leaf) .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 3 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 1 (.ask 2 (.ask 5 (.ask 7 .leaf .leaf) (.ask 7 .leaf .leaf)) (.ask 0 .leaf .leaf)) (.ask 4 (.ask 0 .leaf .leaf) (.ask 2 .leaf .leaf))),
  (.ask 7 .leaf .leaf),
  (.ask 2 (.ask 7 .leaf .leaf) .leaf),
  (.ask 6 (.ask 7 .leaf .leaf) .leaf),
  (.ask 4 (.ask 2 (.ask 5 .leaf .leaf) .leaf) (.ask 5 (.ask 6 .leaf .leaf) (.ask 2 .leaf .leaf))),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf .leaf),
  (.ask 2 .leaf (.ask 5 .leaf .leaf)),
  (.ask 2 .leaf .leaf)]
-- END TREES
theorem adaptiveLower (f : Nat → Nat) (r : Nat) (hr : ∀ i ∈ groups.headD [], f i < 2^r)
    (hinj : ∀ i ∈ groups.headD [], ∀ j ∈ groups.headD [], f i = f j → i = j) : 6 ≤ r := by
  have nd : ((groups.headD []).map f).Nodup := by
    apply List.pairwise_map.mpr
    have d : (groups.headD []).Nodup := by decide +kernel
    apply List.Pairwise.imp_of_mem _ d
    intro i j hi hj ne eq
    exact ne (hinj i hi j hj eq)
  have l := nd.length_le_of_subset (l₂:=List.range (2^r)) (by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mpr (hr i hi))
  rw [List.length_map,show (groups.headD []).length = 41 by decide +kernel,List.length_range] at l
  by_cases h : 6 ≤ r
  · exact h
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem adaptiveUpper : ∃ ts : List Query, works ts := by
  refine ⟨forest, ?_⟩
  unfold works
  decide +kernel
end Boundary

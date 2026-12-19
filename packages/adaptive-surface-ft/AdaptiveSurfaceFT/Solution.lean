module
public import Init
@[expose] public section
namespace AdaptiveSurfaceFT
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000
-- BEGIN DATA
def groups : List (List Nat) := [
  [0, 2, 3, 6, 8, 9, 32, 40, 41, 48, 51, 64, 80, 160, 162, 164, 228, 272, 275, 277, 278, 325, 384, 386, 434, 436, 513, 516, 545, 577, 593, 610, 677, 679, 741, 788, 791, 804, 805, 807, 836],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0],
  [0, 9],
  [9],
  [9],
  [9],
  [9],
  [9],
  [9],
  [9],
  [0, 9, 32, 41, 99, 144, 277],
  [144],
  [144],
  [144],
  [144],
  [41, 99, 677],
  [41, 99],
  [41, 99, 677],
  [41, 99],
  [41, 99],
  [41],
  [677],
  [41],
  [677],
  [32, 41, 144],
  [32],
  [32],
  [32],
  [32],
  [32],
  [32],
  [32],
  [32],
  [32, 277],
  [277],
  [277],
  [277],
  [277],
  [277],
  [0, 8, 32, 40, 513, 545, 610, 788],
  [513],
  [513],
  [513],
  [513],
  [513],
  [513],
  [513],
  [513],
  [513],
  [513],
  [513],
  [8],
  [8],
  [8],
  [8],
  [8],
  [8],
  [8],
  [8, 40, 164, 513, 610, 788],
  [40, 610],
  [40, 164, 610],
  [40, 610],
  [40],
  [40],
  [164],
  [40],
  [164],
  [40, 545, 788],
  [788],
  [788],
  [788],
  [788],
  [788],
  [788],
  [788],
  [788],
  [788],
  [788],
  [545],
  [545],
  [545],
  [545],
  [545],
  [545],
  [545],
  [0, 6, 51, 80, 162, 275, 277, 325, 386, 513, 593, 788, 836],
  [386, 836],
  [386, 836],
  [386, 836],
  [386, 836],
  [386],
  [386],
  [386],
  [162, 274, 593],
  [162],
  [162],
  [162],
  [162],
  [162],
  [162],
  [162],
  [162],
  [593],
  [593],
  [593],
  [593],
  [593],
  [593],
  [593],
  [593],
  [593],
  [162, 274],
  [274],
  [274],
  [274],
  [274],
  [807],
  [807],
  [807],
  [807],
  [6, 51, 80, 131, 138, 170, 275, 593],
  [6],
  [6, 138],
  [6],
  [6, 138],
  [138],
  [6],
  [6],
  [138],
  [6],
  [6],
  [51],
  [51],
  [51],
  [51],
  [51],
  [51],
  [51],
  [51],
  [51],
  [51],
  [51],
  [51, 131, 138],
  [325],
  [325],
  [131],
  [131],
  [325],
  [325],
  [131],
  [131],
  [6, 80, 163, 170, 275],
  [80],
  [80],
  [80],
  [80],
  [80],
  [80],
  [80],
  [80],
  [80],
  [163],
  [163],
  [163],
  [163],
  [163, 170],
  [170],
  [170],
  [170],
  [170],
  [170],
  [170],
  [275],
  [275],
  [275],
  [275],
  [275],
  [275],
  [275],
  [275],
  [0, 2, 3, 5, 6, 48, 51, 64, 96, 160, 162, 164, 228, 272, 278, 384, 386, 434, 436, 513, 516, 577, 596, 609, 677, 679, 741, 788, 791, 804, 805, 807],
  [434],
  [434],
  [577],
  [577],
  [577],
  [577],
  [577],
  [577],
  [577],
  [2],
  [2],
  [2],
  [2],
  [2],
  [2],
  [2],
  [2],
  [2],
  [2, 146, 228, 596],
  [228],
  [228],
  [228],
  [791],
  [791],
  [791],
  [791],
  [146, 609],
  [596],
  [146, 596],
  [146],
  [596],
  [146, 596],
  [146],
  [609, 679],
  [609, 679],
  [609],
  [609, 679],
  [609, 679],
  [609],
  [609],
  [609],
  [609],
  [3, 10, 35, 42, 64, 85, 96, 278, 577, 609],
  [64],
  [10, 64],
  [64],
  [10, 64],
  [64],
  [10],
  [64],
  [10],
  [64],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3],
  [3, 10, 35, 42, 85, 147, 278],
  [278],
  [278],
  [278],
  [278],
  [278],
  [278],
  [278],
  [278],
  [741],
  [741],
  [35],
  [35],
  [741],
  [741],
  [35],
  [35],
  [42, 96, 147],
  [96],
  [42, 96],
  [42],
  [42, 96],
  [96],
  [42, 96],
  [42],
  [42, 96],
  [96],
  [96],
  [96],
  [85],
  [85, 147],
  [147],
  [85],
  [85, 147],
  [147],
  [2, 3, 5, 48, 160, 272, 278, 384, 516, 594],
  [384],
  [384],
  [384],
  [384],
  [384],
  [384],
  [48, 384],
  [48],
  [48],
  [48],
  [48],
  [48],
  [48],
  [48],
  [48],
  [48],
  [48],
  [48],
  [5],
  [5],
  [5],
  [5],
  [5],
  [5],
  [5, 160, 272],
  [272],
  [272],
  [272],
  [272],
  [272],
  [272],
  [272],
  [272],
  [272],
  [272],
  [805],
  [805],
  [805],
  [805],
  [83, 160, 272],
  [160],
  [160],
  [160],
  [160],
  [160],
  [160],
  [160],
  [160],
  [83],
  [83],
  [83],
  [83],
  [83],
  [48, 136, 168, 272, 436, 516, 594],
  [436],
  [436],
  [436],
  [136, 516],
  [516],
  [516],
  [136, 516],
  [136, 516],
  [516],
  [516],
  [136, 516],
  [136, 516],
  [516],
  [516],
  [168, 516, 804],
  [804],
  [168],
  [168, 804],
  [804],
  [168],
  [168],
  [594],
  [594],
  [594],
  [594]]
def hard : List Nat := [513, 2, 272, 32, 516, 6, 8, 9, 788, 278, 40, 41, 64, 577, 80, 593]
def masks : List Nat := [1, 2, 4, 6, 8, 9, 12, 16, 20, 32, 40, 64, 65, 68, 72, 73, 80, 84, 128, 130, 132, 134, 136, 160, 168, 192]
def histories : List Nat := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 12288, 12416, 12480, 12482, 12483, 12484, 12544, 16384, 16640, 16644, 16646, 16768, 20480, 20736, 20800, 20804, 20805, 20806, 20832, 20864, 22528, 24576, 24832, 24960, 24964, 24966, 24967, 24968, 25024, 25088, 28672, 28928, 29120, 29124, 29136, 29696, 32768, 36864, 37376, 37440, 37448, 37449, 37452, 37456, 37472, 37632, 37888, 38912, 40960, 41472, 41600, 41608, 41610, 41612, 41728, 49152, 49664, 49920, 49928, 49932, 49934, 49952, 50048, 51200, 57344, 57856, 58112, 58240, 58248, 58252, 58254, 58256, 58272, 58368, 59392, 61440, 61952, 62336, 62400, 62408, 62414, 62415, 65536, 73728, 74752, 74880, 74896, 74898, 74912, 75776, 81920, 82944, 83200, 83216, 83220, 83222, 83232, 83328, 83968, 86016, 87040, 87296, 87360, 87376, 87380, 87381, 87384, 87552, 90112, 91392, 91520, 91540, 91542, 94208, 95680, 95712, 96256, 98304, 99328, 99840, 99856, 99864, 99866, 99868, 99872, 99968, 100096, 100352, 102400, 103424, 103936, 104000, 104016, 104024, 104025, 104026, 104032, 104064, 104448, 106496, 110592, 111616, 112128, 112256, 112320, 112336, 112344, 112346, 114688, 115712, 116224, 116480, 116496, 116504, 116508, 116509, 116544, 118784, 120576, 120668, 120670, 120704, 122880, 124416, 124672, 124800, 124824, 124828, 124830, 126976, 128000, 128512, 128768, 128960, 128976, 128984, 128988, 131072, 133120, 133152, 135168, 137216, 137280, 137312, 137313, 137320, 137728, 139264, 141312, 141440, 141472, 141474, 141476, 141488, 141568, 142336, 147456, 149504, 149760, 149792, 151552, 153600, 153920, 153952, 155648, 157696, 157952, 158080, 158112, 158116, 158118, 159744, 161792, 162176, 162240, 162272, 162278, 162279, 162280, 162304, 163840, 165888, 166400, 166432, 166440, 166441, 166444, 166464, 166656, 167936, 172032, 176128, 178176, 178688, 178816, 178880, 178912, 178920, 178922, 178923, 178924, 178928, 178944, 179200, 180224, 182272, 182784, 183040, 183072, 183080, 183084, 183088, 183296, 184320, 186368, 186880, 187136, 187200, 187232, 187240, 187244, 188416, 190464, 190976, 191232, 191360, 191392, 191400, 191404, 191406, 191407, 191424, 192512, 195072, 195328, 195456, 195560, 195564, 195566, 196608, 198656, 199680, 199712, 199728, 199730, 199808, 204800, 206848, 207872, 208000, 208032, 208048, 208050, 208051, 208056, 208064, 208384, 208896, 210944, 211968, 212192, 212208, 212212, 212224, 212992, 215040, 216064, 216320, 216352, 216368, 216372, 216374, 216376, 216448, 216576, 217088, 219136, 220480, 220512, 221184, 223232, 224256, 224512, 224640, 224672, 224688, 224692, 224694, 225280, 228736, 228800, 228854, 228855, 229376, 231424, 232960, 232992, 237568, 239616, 240640, 241152, 241280, 241312, 241328, 241336, 241338, 241340, 241408, 245760, 247808, 249344, 249600, 249632, 249656, 249660, 257024, 257536, 257968, 257976]
-- END DATA
def bit (m c : Nat) : Bool :=
  let x := m &&& c
  x.testBit 0 ^^ x.testBit 1 ^^ x.testBit 2 ^^ x.testBit 3 ^^ x.testBit 4 ^^ x.testBit 5 ^^ x.testBit 6 ^^ x.testBit 7
def op (m : Nat) : Nat :=
  (if m.testBit 0 then 2600 else 0) ^^^ (if m.testBit 1 then 41600 else 0) ^^^
  (if m.testBit 2 then 130 else 0) ^^^ (if m.testBit 3 then 133120 else 0) ^^^
  (if m.testBit 4 then 325 else 0) ^^^ (if m.testBit 5 then 83200 else 0) ^^^
  (if m.testBit 6 then 20 else 0) ^^^ (if m.testBit 7 then 20480 else 0)
def wt (m : Nat) : Nat :=
  ((List.range 9).filter fun i => ((op m >>> (2*i)) &&& 3) != 0).length
def Allowed (ms : List Nat) : Prop := ∀ m ∈ ms, m ∈ masks
def silent : List Nat := (groups.headD []).filter (· != 0)
def hits (ms : List Nat) (c : Nat) := (ms.filter fun m => bit m c).length
def key (ms : List Nat) (c : Nat) := ms.map fun m => bit m c
def FixedOK (ms : List Nat) : Prop :=
  Allowed ms ∧ (∀ c ∈ silent, 2 ≤ hits ms c) ∧
    (∀ g ∈ groups, (g.map (key ms)).Nodup)
def load (ms : List Nat) := ((ms.map wt).sum)
inductive Query where
  | leaf (label : Nat)
  | ask (mask : Nat) (no yes : Query)
def run : Query → Nat → Nat
  | .leaf x, _ => x
  | .ask m a b, c => if bit m c then run b c else run a c
def sane : Query → Bool
  | .leaf x => x == 0
  | .ask _ a b => sane a && (run b 0 == 0)
def legal : Query → Bool
  | .leaf _ => true
  | .ask m a b => masks.contains m && legal a && legal b
def depth : Query → Nat
  | .leaf _ => 0
  | .ask _ a b => 1 + max (depth a) (depth b)
def mass : Query → Nat
  | .leaf _ => 0
  | .ask m a b => wt m + max (mass a) (mass b)
def cleanPath : Query → List Nat
  | .leaf _ => []
  | .ask m a _ => m :: cleanPath a
def TreeOK (q : Query) : Prop :=
  legal q = true ∧ sane q = true ∧ ∀ c ∈ silent, run q c = c
def Works (ts : List Query) : Prop :=
  ts.length = groups.length ∧ sane (ts.headD (.leaf 1)) = true ∧
  ((ts.zip groups).all fun p => legal p.1 && decide (depth p.1 ≤ 7) &&
    decide (mass p.1 ≤ 28) && p.2.all fun c => run p.1 c == c) = true
-- Finite Pauli model. Low 10 bits of each path word encode the error class.
def parity (v : Nat) : Nat :=
  let a := v ^^^ (v >>> 16)
  let b := a ^^^ (a >>> 8)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 2)
  (d ^^^ (d >>> 1)) &&& 1
def comm (e g : Nat) := parity ((((e &&& 87381) <<< 1) ^^^ ((e &&& 174762) >>> 1)) &&& g)
def signs (e : Nat) : List Nat → Nat
  | [] => 0
  | g::gs => comm e g + 2 * signs e gs
def cls (e : Nat) := signs e [2600,41600,130,133120,325,83200,20,20480,4161,42]
def six := [2600,257794,83013,131774,20935,62291]
def order := [[1,4,2,5],[0,6,4,5,7,8],[0,1,3,5,7,8],[0,3,1,4,2,8],[0,1,3,4,6,7],[0,4,6,2,3,7]]
def gates (j g : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | i::is =>
    let tail := g ^^^ (g &&& (3 <<< (2*i)))
    let vals := (List.range 15).map fun u =>
      let p := u+1
      let e := (if p.testBit 0 then tail else 0) ^^^ ((p >>> 2) <<< (2*i))
      let s := (signs e six &&& (64 - 2^(j+1))) + (if p.testBit 1 then 2^j else 0)
      (e,s)
    vals ++ gates j tail is
def events : List (Nat × Nat) :=
  ((List.range 9).flatMap fun i => [1,2,3].map fun p =>
    let e := p <<< (2*i)
    (e,signs e six)) ++
  ((List.range 6).map fun j => (0,2^j)) ++
  ((List.range 6).flatMap fun j => gates j (six[j]?.getD 0) (order[j]?.getD []))
def pathWords : List Nat := 0 :: events.flatMap fun v =>
  let c := cls v.1
  let f := signs v.1 six
  let s := v.2
  [c + 1024 * (s + 64*f + 4096*f), c + 1024 * (64*s + 4096*f), c + 1024 * (4096*s)]
def squash : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x::y::t => if x == y then squash (y::t) else x :: squash (y::t)
def catalog := (histories.zip groups).flatMap fun p => p.2.map fun c => c + 1024*p.1
def radix : Nat → List Nat → List Nat
  | 0,xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::ys =>
    let xs := x::y::ys
    radix n (xs.filter fun a => !a.testBit n) ++ radix n (xs.filter fun a => a.testBit n)

-- A second contract. An earlier fault or closing sign flip must still be corrected
-- exactly. One closing interaction fault may leave one residual data error.
def critical := [2,32,272,513]
def core := [2,32,272,513,6,8,9,40,41,64,80,160,162,278,384,386,516,577,593,788]
def singles := (List.range 9).flatMap fun i => [1,2,3].map fun p => p <<< (2*i)
def small := 0 :: singles.map cls
def sites (m : Nat) := (List.range 9).filter fun i => ((op m >>> (2*i)) &&& 3) != 0
def faults (m : Nat) := (sites m).flatMap fun i => [1,2,3].map fun p => cls (p <<< (2*i))
def necessary : Query → Bool
  | .leaf _ => true
  | .ask m a b => necessary a && (faults m).all fun v => small.contains (v ^^^ run b v)
def checkFaults (g : Nat) (a b : Query) : List Nat → Bool
  | [] => true
  | i::is =>
    let tail := g ^^^ (g &&& (3 <<< (2*i)))
    ((List.range 15).all fun u =>
      let p := u+1
      let e := (if p.testBit 0 then tail else 0) ^^^ ((p >>> 2) <<< (2*i))
      let c := cls e
      small.contains (c ^^^ run (if p.testBit 1 then b else a) c)) &&
    checkFaults tail a b is
def physical : Query → List (List Nat) → Bool
  | .leaf _, os => os.isEmpty
  | .ask _ _ _, [] => false
  | .ask m a b, o::os =>
    (o.length == (sites m).length) && ((sites m).all fun i => o.contains i) &&
    checkFaults (op m) a b o && physical a os
def Robust (t : Query) (os : List (List Nat)) : Prop :=
  TreeOK t ∧ necessary t = true ∧ physical t os = true
def tail : Nat → Query → Query
  | 0,t => t
  | _+1,.leaf x => .leaf x
  | n+1,.ask _ a _ => tail n a
def Protected (t : Query) : Prop := sane t = true ∧ legal t = true ∧ necessary t = true
theorem catalog_exact : pathWords.length = 1630 ∧ histories.length = 374 ∧
    groups.length = 374 ∧ histories.head? = some 0 ∧ (groups.headD []).length = 41 ∧
    squash (radix 28 pathWords) = catalog := by decide +kernel

theorem radix_mem (n v : Nat) (xs : List Nat) : v ∈ radix n xs ↔ v ∈ xs := by
  induction n generalizing xs with
  | zero => simp [radix]
  | succ n ih =>
    match xs with
    | [] => simp [radix]
    | [x] => simp [radix]
    | x::y::zs =>
      rw [radix, List.mem_append, ih, ih, List.mem_filter, List.mem_filter]
      cases v.testBit n <;> simp

theorem squash_mem (v : Nat) (xs : List Nat) : v ∈ squash xs ↔ v ∈ xs := by
  match xs with
  | [] => simp [squash]
  | [x] => simp [squash]
  | x::y::zs =>
    rw [squash]
    split
    · next h =>
        have := eq_of_beq h
        subst x
        rw [squash_mem v (y::zs)]
        simp
    · rw [List.mem_cons,squash_mem v (y::zs)]
      simp

theorem path_iff (v : Nat) : v ∈ pathWords ↔ v ∈ catalog := by
  rw [← catalog_exact.2.2.2.2.2,squash_mem,radix_mem]

theorem masks_exact : (List.range 256).filter (fun m => m != 0 && decide (wt m ≤ 4)) = masks := by
  decide +kernel
theorem zero_ignored : ∀ c ∈ silent, c ≠ 0 := by decide +kernel
theorem witnesses : 513 ∈ silent ∧ 2 ∈ silent ∧ 272 ∈ silent ∧ 32 ∈ silent := by decide +kernel

def count (m : Nat) : Nat :=
  (bit m 513).toNat + (bit m 2).toNat + (bit m 272).toNat + (bit m 32).toNat
theorem row_capacity : ∀ m ∈ masks, count m ≤ 1 ∧ 4 * count m ≤ wt m := by decide +kernel

theorem totals (ms : List Nat) (h : Allowed ms) :
    let w := hits ms 513 + hits ms 2 + hits ms 272 + hits ms 32
    w ≤ ms.length ∧ 4*w ≤ load ms := by
  have step (m c : Nat) (xs : List Nat) :
      hits (m::xs) c = hits xs c + (bit m c).toNat := by
    unfold hits
    simp only [List.filter_cons]
    cases bit m c <;> simp
  induction ms with
  | nil => simp [hits, load]
  | cons m xs ih =>
    have hx : Allowed xs := fun i hi => h i (by simp [hi])
    have i := ih hx
    have r := row_capacity m (h m (by simp))
    simp only [count] at r
    simp only [load, List.map_cons, List.sum_cons, step, List.length_cons] at *
    omega

theorem fixed_lower (ms : List Nat) (h : FixedOK ms) : 8 ≤ ms.length ∧ 32 ≤ load ms := by
  obtain ⟨a,b,c,d⟩ := witnesses
  have e := h.2.1 _ a
  have f := h.2.1 _ b
  have g := h.2.1 _ c
  have i := h.2.1 _ d
  have u := totals ms h.1
  omega

theorem fixed_upper : ∃ ms : List Nat, FixedOK ms ∧ ms.length = 8 ∧ load ms = 32 := by
  refine ⟨[1,2,20,32,73,80,134,168], ?_⟩
  unfold FixedOK Allowed
  decide +kernel

-- A branching certificate of a negative set-cover instance.
def avoid (m : Nat) (xs : List Nat) : List Nat := xs.filter fun c => !(bit m c)
def obstruct : Nat → List Nat → Bool
  | 0, xs => !xs.isEmpty
  | _+1, [] => false
  | n+1, c::cs => masks.all fun m =>
    !(bit m c) || obstruct n (avoid m cs)

theorem obstruct_sound (n : Nat) (xs ms : List Nat) (h : obstruct n xs = true)
    (ha : Allowed ms) (hl : ms.length ≤ n) :
    ∃ c ∈ xs, ∀ m ∈ ms, bit m c = false := by
  induction n generalizing xs ms with
  | zero =>
    have : ms = [] := by simpa using hl
    subst ms
    cases xs with
    | nil => simp [obstruct] at h
    | cons c cs => exact ⟨c, by simp, by simp⟩
  | succ n ih =>
    cases xs with
    | nil => simp [obstruct] at h
    | cons c cs =>
      by_cases hit : ∃ m ∈ ms, bit m c = true
      · obtain ⟨m,hm,hb⟩ := hit
        have hsub : obstruct n (avoid m cs) = true := by
          simpa [hb] using (List.all_eq_true.mp h m (ha m hm))
        have he : Allowed (ms.erase m) := fun i hi => ha i (List.mem_of_mem_erase hi)
        have hlen : (ms.erase m).length ≤ n := by
          rw [List.length_erase_of_mem hm]
          omega
        obtain ⟨v,hv,hh⟩ := ih _ _ hsub he hlen
        obtain ⟨hvc,hmv⟩ := List.mem_filter.mp hv
        refine ⟨v, List.mem_cons_of_mem _ hvc, ?_⟩
        intro i hi
        by_cases eq : i = m
        · subst i
          simpa using hmv
        · exact hh i ((List.mem_erase_of_ne eq).mpr hi)
      · exact ⟨c, by simp, fun m hm => Bool.eq_false_iff.mpr (fun u => hit ⟨m, hm, u⟩)⟩

theorem five_miss : obstruct 5 hard = true := by decide +kernel
theorem hard_subset : ∀ c ∈ hard, c ∈ silent := by decide +kernel
theorem missed (ms : List Nat) (ha : Allowed ms) (hl : ms.length ≤ 5) :
    ∃ c ∈ silent, ∀ m ∈ ms, bit m c = false := by
  obtain ⟨c,hc,h⟩ := obstruct_sound 5 hard ms five_miss ha hl
  exact ⟨c,hard_subset c hc,h⟩

theorem allow_path (t : Query) (hl : legal t = true) : Allowed (cleanPath t) := by
  induction t with
  | leaf x => simp [Allowed,cleanPath]
  | ask m a b ih _ =>
    simp only [legal, Bool.and_eq_true, List.contains_iff_mem] at hl
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hl.1.1
    · exact ih hl.1.2 v hv

theorem silent_walk (t : Query) (c : Nat) (h : sane t = true)
    (miss : ∀ m ∈ cleanPath t, bit m c = false) : run t c = 0 := by
  induction t with
  | leaf v => simpa [sane,run] using h
  | ask m a b ih _ =>
    simp only [sane,Bool.and_eq_true] at h
    simp only [run,miss m (by simp [cleanPath])]
    simpa using ih h.1 (fun i hi => miss i (by simp [cleanPath,hi]))

theorem quiet_prefix (n : Nat) (t : Query) (c : Nat) (h : sane t = true)
    (hd : depth t ≤ n+1)
    (miss : ∀ m ∈ (cleanPath t).take n, bit m c = false) : run t c = 0 := by
  induction n generalizing t with
  | zero =>
    cases t with
    | leaf x => simpa [sane,run] using h
    | ask m a b =>
      cases a <;> cases b <;> simp [depth,sane,run] at h hd ⊢ <;> grind
  | succ n ih =>
    cases t with
    | leaf x => simpa [sane,run] using h
    | ask m a b =>
      simp only [sane,Bool.and_eq_true] at h
      simp only [cleanPath,List.take_succ_cons] at miss
      simp only [depth] at hd
      simpa [run,miss m (by simp)] using
        ih a h.1 (by omega) (fun i hi => miss i (by simp [hi]))

theorem adaptive_lower (t : Query) (h : TreeOK t) : 7 ≤ depth t ∧ 6 ≤ (cleanPath t).length := by
  have hp := allow_path t h.1
  constructor
  · apply Classical.byContradiction
    intro hn
    obtain ⟨c,hc,hmiss⟩ := missed ((cleanPath t).take 5)
      (fun i hi => hp i (List.mem_of_mem_take hi)) (by simp; omega)
    exact zero_ignored c hc ((h.2.2 c hc).symm.trans (quiet_prefix 5 t c h.2.1 (by omega) hmiss))
  · apply Classical.byContradiction
    intro hn
    obtain ⟨c,hc,hmiss⟩ := missed (cleanPath t) hp (by omega)
    exact zero_ignored c hc ((h.2.2 c hc).symm.trans (silent_walk t c h.2.1 hmiss))

def forest : List Query := [
  (.ask 32 (.ask 20 (.ask 1 (.ask 132 (.ask 72 (.ask 2 (.leaf 0) (.ask 2 (.leaf 0) (.leaf 2))) (.ask 8 (.ask 64 (.leaf 0) (.leaf 64)) (.leaf 8))) (.ask 2 (.ask 4 (.ask 128 (.leaf 0) (.leaf 384)) (.leaf 788)) (.ask 4 (.leaf 386) (.leaf 278)))) (.ask 73 (.ask 8 (.ask 64 (.leaf 0) (.leaf 577)) (.leaf 9)) (.ask 2 (.ask 4 (.leaf 513) (.leaf 277)) (.ask 4 (.leaf 3) (.leaf 791))))) (.ask 1 (.ask 4 (.ask 16 (.leaf 0) (.ask 64 (.leaf 272) (.leaf 80))) (.ask 2 (.ask 64 (.leaf 516) (.leaf 836)) (.leaf 6))) (.ask 4 (.ask 64 (.leaf 275) (.leaf 593)) (.leaf 325)))) (.ask 1 (.ask 20 (.ask 128 (.ask 40 (.ask 8 (.leaf 0) (.leaf 40)) (.ask 64 (.leaf 32) (.leaf 610))) (.ask 2 (.ask 4 (.leaf 160) (.leaf 436)) (.leaf 162))) (.ask 4 (.ask 128 (.leaf 48) (.leaf 434)) (.ask 64 (.ask 128 (.leaf 804) (.leaf 164)) (.leaf 228)))) (.ask 6 (.ask 4 (.ask 8 (.leaf 545) (.leaf 41)) (.ask 128 (.leaf 807) (.leaf 679))) (.ask 128 (.ask 4 (.leaf 51) (.leaf 805)) (.ask 64 (.leaf 677) (.leaf 741)))))),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.leaf 0),
  (.ask 8 (.leaf 0) (.leaf 9)),
  (.leaf 9),
  (.leaf 9),
  (.leaf 9),
  (.leaf 9),
  (.leaf 9),
  (.leaf 9),
  (.leaf 9),
  (.ask 32 (.ask 1 (.ask 128 (.leaf 0) (.leaf 144)) (.ask 4 (.leaf 9) (.leaf 277))) (.ask 8 (.ask 64 (.leaf 32) (.leaf 99)) (.leaf 41))),
  (.leaf 144),
  (.leaf 144),
  (.leaf 144),
  (.leaf 144),
  (.ask 4 (.ask 8 (.leaf 99) (.leaf 41)) (.leaf 677)),
  (.ask 8 (.leaf 99) (.leaf 41)),
  (.ask 4 (.ask 8 (.leaf 99) (.leaf 41)) (.leaf 677)),
  (.ask 8 (.leaf 99) (.leaf 41)),
  (.ask 8 (.leaf 99) (.leaf 41)),
  (.leaf 41),
  (.leaf 677),
  (.leaf 41),
  (.leaf 677),
  (.ask 8 (.ask 128 (.leaf 32) (.leaf 144)) (.leaf 41)),
  (.leaf 32),
  (.leaf 32),
  (.leaf 32),
  (.leaf 32),
  (.leaf 32),
  (.leaf 32),
  (.leaf 32),
  (.leaf 32),
  (.ask 4 (.leaf 32) (.leaf 277)),
  (.leaf 277),
  (.leaf 277),
  (.leaf 277),
  (.leaf 277),
  (.leaf 277),
  (.ask 9 (.ask 32 (.ask 4 (.leaf 0) (.leaf 788)) (.ask 64 (.leaf 32) (.leaf 610))) (.ask 32 (.ask 8 (.leaf 513) (.leaf 8)) (.ask 8 (.leaf 545) (.leaf 40)))),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 513),
  (.leaf 8),
  (.leaf 8),
  (.leaf 8),
  (.leaf 8),
  (.leaf 8),
  (.leaf 8),
  (.leaf 8),
  (.ask 8 (.ask 4 (.ask 64 (.leaf 513) (.leaf 610)) (.ask 128 (.leaf 788) (.leaf 164))) (.ask 32 (.leaf 8) (.leaf 40))),
  (.ask 8 (.leaf 610) (.leaf 40)),
  (.ask 4 (.ask 8 (.leaf 610) (.leaf 40)) (.leaf 164)),
  (.ask 8 (.leaf 610) (.leaf 40)),
  (.leaf 40),
  (.leaf 40),
  (.leaf 164),
  (.leaf 40),
  (.leaf 164),
  (.ask 4 (.ask 8 (.leaf 545) (.leaf 40)) (.leaf 788)),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 788),
  (.leaf 545),
  (.leaf 545),
  (.leaf 545),
  (.leaf 545),
  (.leaf 545),
  (.leaf 545),
  (.leaf 545),
  (.ask 2 (.ask 1 (.ask 4 (.ask 64 (.leaf 0) (.leaf 80)) (.ask 64 (.leaf 788) (.leaf 836))) (.ask 4 (.ask 64 (.leaf 513) (.leaf 593)) (.ask 64 (.leaf 277) (.leaf 325)))) (.ask 4 (.ask 32 (.ask 128 (.leaf 275) (.leaf 386)) (.ask 128 (.leaf 51) (.leaf 162))) (.leaf 6))),
  (.ask 4 (.leaf 386) (.leaf 836)),
  (.ask 4 (.leaf 386) (.leaf 836)),
  (.ask 4 (.leaf 386) (.leaf 836)),
  (.ask 4 (.leaf 386) (.leaf 836)),
  (.leaf 386),
  (.leaf 386),
  (.leaf 386),
  (.ask 64 (.ask 128 (.leaf 274) (.leaf 162)) (.leaf 593)),
  (.leaf 162),
  (.leaf 162),
  (.leaf 162),
  (.leaf 162),
  (.leaf 162),
  (.leaf 162),
  (.leaf 162),
  (.leaf 162),
  (.leaf 593),
  (.leaf 593),
  (.leaf 593),
  (.leaf 593),
  (.leaf 593),
  (.leaf 593),
  (.leaf 593),
  (.leaf 593),
  (.leaf 593),
  (.ask 128 (.leaf 274) (.leaf 162)),
  (.leaf 274),
  (.leaf 274),
  (.leaf 274),
  (.leaf 274),
  (.leaf 807),
  (.leaf 807),
  (.leaf 807),
  (.leaf 807),
  (.ask 1 (.ask 8 (.ask 4 (.leaf 80) (.leaf 6)) (.ask 32 (.leaf 138) (.leaf 170))) (.ask 160 (.ask 64 (.leaf 275) (.leaf 593)) (.ask 128 (.leaf 51) (.leaf 131)))),
  (.leaf 6),
  (.ask 4 (.leaf 138) (.leaf 6)),
  (.leaf 6),
  (.ask 4 (.leaf 138) (.leaf 6)),
  (.leaf 138),
  (.leaf 6),
  (.leaf 6),
  (.leaf 138),
  (.leaf 6),
  (.leaf 6),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.leaf 51),
  (.ask 8 (.ask 128 (.leaf 51) (.leaf 131)) (.leaf 138)),
  (.leaf 325),
  (.leaf 325),
  (.leaf 131),
  (.leaf 131),
  (.leaf 325),
  (.leaf 325),
  (.leaf 131),
  (.leaf 131),
  (.ask 4 (.ask 128 (.ask 64 (.leaf 275) (.leaf 80)) (.ask 8 (.leaf 163) (.leaf 170))) (.leaf 6)),
  (.leaf 80),
  (.leaf 80),
  (.leaf 80),
  (.leaf 80),
  (.leaf 80),
  (.leaf 80),
  (.leaf 80),
  (.leaf 80),
  (.leaf 80),
  (.leaf 163),
  (.leaf 163),
  (.leaf 163),
  (.leaf 163),
  (.ask 8 (.leaf 163) (.leaf 170)),
  (.leaf 170),
  (.leaf 170),
  (.leaf 170),
  (.leaf 170),
  (.leaf 170),
  (.leaf 170),
  (.leaf 275),
  (.leaf 275),
  (.leaf 275),
  (.leaf 275),
  (.leaf 275),
  (.leaf 275),
  (.leaf 275),
  (.leaf 275),
  (.ask 4 (.ask 80 (.ask 2 (.ask 128 (.ask 1 (.leaf 0) (.leaf 513)) (.ask 32 (.leaf 384) (.leaf 160))) (.ask 128 (.ask 1 (.leaf 2) (.leaf 3)) (.ask 32 (.leaf 386) (.leaf 162)))) (.ask 160 (.ask 64 (.ask 128 (.leaf 272) (.leaf 434)) (.ask 1 (.leaf 64) (.leaf 577))) (.ask 1 (.ask 64 (.leaf 48) (.leaf 96)) (.ask 64 (.leaf 51) (.leaf 609))))) (.ask 65 (.ask 80 (.ask 32 (.ask 2 (.leaf 516) (.leaf 6)) (.ask 128 (.leaf 804) (.leaf 164))) (.ask 128 (.ask 2 (.leaf 788) (.leaf 278)) (.ask 64 (.leaf 436) (.leaf 741)))) (.ask 130 (.ask 32 (.ask 64 (.leaf 5) (.leaf 596)) (.ask 128 (.leaf 805) (.leaf 679))) (.ask 80 (.ask 128 (.leaf 807) (.leaf 677)) (.ask 64 (.leaf 791) (.leaf 228)))))),
  (.leaf 434),
  (.leaf 434),
  (.leaf 577),
  (.leaf 577),
  (.leaf 577),
  (.leaf 577),
  (.leaf 577),
  (.leaf 577),
  (.leaf 577),
  (.leaf 2),
  (.leaf 2),
  (.leaf 2),
  (.leaf 2),
  (.leaf 2),
  (.leaf 2),
  (.leaf 2),
  (.leaf 2),
  (.leaf 2),
  (.ask 4 (.ask 128 (.leaf 2) (.leaf 146)) (.ask 128 (.leaf 596) (.leaf 228))),
  (.leaf 228),
  (.leaf 228),
  (.leaf 228),
  (.leaf 791),
  (.leaf 791),
  (.leaf 791),
  (.leaf 791),
  (.ask 64 (.leaf 146) (.leaf 609)),
  (.leaf 596),
  (.ask 4 (.leaf 146) (.leaf 596)),
  (.leaf 146),
  (.leaf 596),
  (.ask 4 (.leaf 146) (.leaf 596)),
  (.leaf 146),
  (.ask 4 (.leaf 609) (.leaf 679)),
  (.ask 4 (.leaf 609) (.leaf 679)),
  (.leaf 609),
  (.ask 4 (.leaf 609) (.leaf 679)),
  (.ask 4 (.leaf 609) (.leaf 679)),
  (.leaf 609),
  (.leaf 609),
  (.leaf 609),
  (.leaf 609),
  (.ask 1 (.ask 4 (.ask 32 (.ask 8 (.leaf 64) (.leaf 10)) (.ask 8 (.leaf 96) (.leaf 42))) (.leaf 278)) (.ask 4 (.ask 32 (.ask 64 (.leaf 3) (.leaf 577)) (.ask 64 (.leaf 35) (.leaf 609))) (.leaf 85))),
  (.leaf 64),
  (.ask 8 (.leaf 64) (.leaf 10)),
  (.leaf 64),
  (.ask 8 (.leaf 64) (.leaf 10)),
  (.leaf 64),
  (.leaf 10),
  (.leaf 64),
  (.leaf 10),
  (.leaf 64),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.leaf 3),
  (.ask 160 (.ask 4 (.ask 8 (.leaf 3) (.leaf 10)) (.ask 64 (.leaf 278) (.leaf 85))) (.ask 8 (.ask 128 (.leaf 35) (.leaf 147)) (.leaf 42))),
  (.leaf 278),
  (.leaf 278),
  (.leaf 278),
  (.leaf 278),
  (.leaf 278),
  (.leaf 278),
  (.leaf 278),
  (.leaf 278),
  (.leaf 741),
  (.leaf 741),
  (.leaf 35),
  (.leaf 35),
  (.leaf 741),
  (.leaf 741),
  (.leaf 35),
  (.leaf 35),
  (.ask 8 (.ask 64 (.leaf 147) (.leaf 96)) (.leaf 42)),
  (.leaf 96),
  (.ask 8 (.leaf 96) (.leaf 42)),
  (.leaf 42),
  (.ask 8 (.leaf 96) (.leaf 42)),
  (.leaf 96),
  (.ask 8 (.leaf 96) (.leaf 42)),
  (.leaf 42),
  (.ask 8 (.leaf 96) (.leaf 42)),
  (.leaf 96),
  (.leaf 96),
  (.leaf 96),
  (.leaf 85),
  (.ask 4 (.leaf 147) (.leaf 85)),
  (.leaf 147),
  (.leaf 85),
  (.ask 4 (.leaf 147) (.leaf 85)),
  (.leaf 147),
  (.ask 6 (.ask 4 (.ask 32 (.ask 128 (.leaf 272) (.leaf 384)) (.ask 128 (.leaf 48) (.leaf 160))) (.leaf 278)) (.ask 1 (.ask 4 (.ask 64 (.leaf 2) (.leaf 594)) (.leaf 516)) (.ask 4 (.leaf 3) (.leaf 5)))),
  (.leaf 384),
  (.leaf 384),
  (.leaf 384),
  (.leaf 384),
  (.leaf 384),
  (.leaf 384),
  (.ask 128 (.leaf 48) (.leaf 384)),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 48),
  (.leaf 5),
  (.leaf 5),
  (.leaf 5),
  (.leaf 5),
  (.leaf 5),
  (.leaf 5),
  (.ask 4 (.ask 128 (.leaf 272) (.leaf 160)) (.leaf 5)),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 272),
  (.leaf 805),
  (.leaf 805),
  (.leaf 805),
  (.leaf 805),
  (.ask 64 (.ask 128 (.leaf 272) (.leaf 160)) (.leaf 83)),
  (.leaf 160),
  (.leaf 160),
  (.leaf 160),
  (.leaf 160),
  (.leaf 160),
  (.leaf 160),
  (.leaf 160),
  (.leaf 160),
  (.leaf 83),
  (.leaf 83),
  (.leaf 83),
  (.leaf 83),
  (.leaf 83),
  (.ask 6 (.ask 32 (.ask 8 (.leaf 272) (.leaf 136)) (.ask 8 (.leaf 48) (.leaf 168))) (.ask 4 (.leaf 594) (.ask 128 (.leaf 516) (.leaf 436)))),
  (.leaf 436),
  (.leaf 436),
  (.leaf 436),
  (.ask 4 (.leaf 136) (.leaf 516)),
  (.leaf 516),
  (.leaf 516),
  (.ask 4 (.leaf 136) (.leaf 516)),
  (.ask 4 (.leaf 136) (.leaf 516)),
  (.leaf 516),
  (.leaf 516),
  (.ask 4 (.leaf 136) (.leaf 516)),
  (.ask 4 (.leaf 136) (.leaf 516)),
  (.leaf 516),
  (.leaf 516),
  (.ask 4 (.leaf 168) (.ask 32 (.leaf 516) (.leaf 804))),
  (.leaf 804),
  (.leaf 168),
  (.ask 4 (.leaf 168) (.leaf 804)),
  (.leaf 804),
  (.leaf 168),
  (.leaf 168),
  (.leaf 594),
  (.leaf 594),
  (.leaf 594),
  (.leaf 594)]
theorem adaptive_upper : ∃ ts : List Query, Works ts ∧
    (cleanPath (ts.headD (.leaf 1))).length = 6 ∧ TreeOK (ts.headD (.leaf 1)) := by
  refine ⟨forest, ?_⟩
  unfold Works TreeOK
  decide +kernel
theorem in_silent : ∀ c ∈ core, c ∈ silent := by decide +kernel
theorem fast_cover : ∀ c ∈ core, c ∉ critical → obstruct 5 (core.erase c) = true := by
  decide +kernel

theorem sixth (ms : List Nat) (ha : Allowed ms) (hl : ms.length ≤ 5) :
    ∃ c ∈ core, ∀ m ∈ ms, bit m c = false := by
  exact obstruct_sound 5 core ms (by decide +kernel) ha hl

theorem attack : ∀ c ∈ critical, ∀ m ∈ masks, bit m c = true →
    ∀ n ∈ masks, bit n c = true →
    ∃ v ∈ faults m, bit n v = true ∧ (v ^^^ c) ∉ small := by decide +kernel

theorem peel (n : Nat) (t : Query) (h : Protected t) (hd : depth t ≤ n+2) :
    Protected (tail n t) ∧ depth (tail n t) ≤ 2 ∧
    ∀ c, (∀ m ∈ (cleanPath t).take n, bit m c = false) → run (tail n t) c = run t c := by
  induction n generalizing t with
  | zero => simp [tail,h,show depth t ≤ 2 by omega]
  | succ n ih =>
    cases t with
    | leaf x => simp [tail,h,depth]
    | ask m a b =>
      simp only [Protected,sane,legal,necessary,Bool.and_eq_true] at h
      simp only [depth] at hd
      have hv := ih a ⟨h.1.1,h.2.1.1.2,h.2.2.1⟩ (by omega)
      refine ⟨hv.1,hv.2.1,?_⟩
      intro c hm
      simp only [cleanPath,List.take_succ_cons] at hm
      simpa [tail,run,hm m (by simp)] using hv.2.2 c (fun i hi => hm i (by simp [hi]))

theorem last_two (t : Query) (h : Protected t) (hd : depth t ≤ 2)
    (c : Nat) (hc : c ≠ 0) (hr : run t c = c) :
    c ∉ critical ∧ ∀ d, d ≠ 0 → run t d = d → d = c := by
  cases t with
  | leaf x => simp [Protected,sane,run] at h hr; omega
  | ask m a b =>
    simp only [Protected,sane,legal,necessary,Bool.and_eq_true,List.contains_iff_mem,
               beq_iff_eq] at h
    simp only [depth] at hd
    have left (x : Nat) : run a x = 0 :=
      quiet_prefix 0 a x h.1.1 (by omega) (by simp)
    have pos (x : Nat) (hx : x ≠ 0) (hrx : run (.ask m a b) x = x) :
        bit m x = true ∧ run b x = x := by
      cases e : bit m x <;> simp [run,e,left] at hrx <;> simp_all only [ne_eq] <;> grind
    obtain ⟨mc,bc⟩ := pos c hc hr
    cases b with
    | leaf v => simp [run] at bc h; omega
    | ask n u v =>
      simp only [depth] at hd
      have mem : n ∈ masks := by
        have hh := h.2.1.2
        simp only [legal,Bool.and_eq_true,List.contains_iff_mem] at hh
        exact hh.1.1
      have hu : depth u = 0 := by omega
      have hv : depth v = 0 := by omega
      have const0 (r : Query) (h0 : depth r = 0) (x y : Nat) : run r x = run r y := by
        cases r with
        | leaf x => rfl
        | ask _ _ _ => simp [depth] at h0
      have zu : run u 0 = 0 := by
        have hh := h.1.2
        have hz : bit n 0 = false := by simp [bit]
        simpa [run,hz] using hh
      have u0 (x : Nat) : run u x = 0 := (const0 _ hu x 0).trans zu
      have nc : bit n c = true := by
        cases e : bit n c <;> simp [run,e,u0] at bc ⊢ <;> omega
      have vc (x : Nat) : run v x = c := by
        rw [const0 _ hv x c]
        simpa [run,nc] using bc
      constructor
      · intro hk
        obtain ⟨w,hw,wn,bad⟩ := attack _ hk _ h.2.1.1.1 mc n mem nc
        have hz := List.all_eq_true.mp h.2.2.2 w hw
        exact bad (by simpa [run,wn,vc] using hz)
      · intro d hn hr'
        have p := (pos d hn hr').2
        cases e : bit n d <;> simp [run,e,u0,vc] at p <;> omega

theorem gate_lower (t : Query) (h : TreeOK t) (hn : necessary t = true) : 8 ≤ depth t := by
  by_cases d : 8 ≤ depth t
  · exact d
  let ms := (cleanPath t).take 5
  have ha : Allowed ms := fun i hi => allow_path t h.1 i (List.mem_of_mem_take hi)
  have hl : ms.length ≤ 5 := by simp [ms]; omega
  obtain ⟨c,hc,mc⟩ := sixth ms ha hl
  obtain ⟨hp,hd,he⟩ := peel 5 t ⟨h.2.1,h.1,hn⟩ (by omega)
  have cs := in_silent c hc
  obtain ⟨nk,uniq⟩ := last_two _ hp hd c (zero_ignored c cs) ((he _ mc).trans (h.2.2 c cs))
  obtain ⟨x,hx,mx⟩ := obstruct_sound 5 _ _ (fast_cover c hc nk) ha hl
  have hs := in_silent x (List.mem_of_mem_erase hx)
  have eq := uniq x (zero_ignored x hs) ((he _ mx).trans (h.2.2 x hs))
  subst x
  have nodup : core.Nodup := by decide +kernel
  exact False.elim (nodup.not_mem_erase hx)

def guarded := (Query.ask 84 (.ask 1 (.ask 32 (.ask 134 (.ask 136 (.ask 68 (.leaf 0) (.ask 20 (.ask 2 (.leaf 0) (.leaf 278)) (.ask 64 (.leaf 0) (.leaf 80)))) (.ask 128 (.ask 8 (.leaf 0) (.ask 1 (.leaf 8) (.leaf 9))) (.ask 2 (.ask 1 (.leaf 0) (.leaf 385)) (.ask 32 (.leaf 386) (.leaf 162))))) (.ask 130 (.ask 4 (.ask 128 (.leaf 0) (.leaf 434)) (.ask 16 (.ask 64 (.leaf 516) (.leaf 836)) (.leaf 788))) (.ask 160 (.ask 1 (.leaf 2) (.ask 64 (.leaf 51) (.leaf 3))) (.ask 128 (.ask 16 (.leaf 2) (.leaf 19)) (.ask 1 (.leaf 384) (.leaf 1)))))) (.ask 6 (.ask 136 (.ask 32 (.leaf 0) (.ask 64 (.ask 16 (.leaf 32) (.leaf 0)) (.leaf 32))) (.ask 40 (.ask 1 (.leaf 40) (.leaf 9)) (.ask 8 (.leaf 160) (.leaf 0)))) (.ask 12 (.ask 1 (.ask 128 (.leaf 2) (.leaf 162)) (.leaf 51)) (.ask 16 (.ask 4 (.leaf 2) (.leaf 228)) (.ask 4 (.leaf 9) (.leaf 436)))))) (.ask 72 (.ask 16 (.ask 1 (.leaf 0) (.ask 2 (.ask 32 (.leaf 513) (.leaf 545)) (.leaf 3))) (.ask 2 (.ask 4 (.ask 1 (.leaf 0) (.leaf 5)) (.leaf 277)) (.ask 4 (.leaf 3) (.leaf 791)))) (.ask 9 (.ask 32 (.ask 8 (.leaf 0) (.leaf 9)) (.ask 8 (.leaf 32) (.leaf 41))) (.ask 6 (.ask 16 (.leaf 0) (.leaf 593)) (.ask 32 (.ask 4 (.leaf 3) (.leaf 325)) (.ask 4 (.leaf 35) (.leaf 741))))))) (.ask 4 (.ask 16 (.ask 65 (.ask 64 (.leaf 0) (.leaf 577)) (.ask 2 (.leaf 64) (.ask 64 (.leaf 0) (.leaf 610)))) (.ask 1 (.ask 128 (.ask 32 (.leaf 272) (.leaf 48)) (.leaf 434)) (.ask 32 (.ask 2 (.leaf 5) (.leaf 275)) (.leaf 51)))) (.ask 1 (.ask 130 (.ask 32 (.leaf 516) (.leaf 804)) (.ask 128 (.leaf 6) (.leaf 164))) (.ask 128 (.ask 2 (.leaf 805) (.ask 16 (.ask 32 (.leaf 3) (.leaf 807)) (.leaf 3))) (.ask 2 (.leaf 677) (.leaf 679))))))
def guardOrder : List (List Nat) := [[2, 3, 0, 4], [2, 4, 1, 5], [5, 4, 8, 7], [6, 4, 0, 7], [5, 8, 6, 7], [0, 3, 1, 2]]
theorem gate_upper : ∃ t os, Robust t os ∧ depth t = 8 ∧
    (cleanPath t).length = 6 ∧ mass t ≤ 32 := by
  refine ⟨guarded,guardOrder,?_⟩
  unfold Robust TreeOK
  decide +kernel

end AdaptiveSurfaceFT

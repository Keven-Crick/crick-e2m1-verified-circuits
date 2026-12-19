module
public import Init
@[expose] public section
-- SPDX-License-Identifier: Apache-2.0
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
namespace SpaceTime
abbrev Row := List Nat × List Nat
structure Plan where
  checks : List Nat
  layers : List (List Row)
def basis : List Nat := [2600,41600,130,133120,325,83200,20,20480]
def errors : List Nat := (List.range 9).flatMap (fun i => [1,2,3].map (· <<< (2*i)))
def joinBits (bs : List Bool) := bs.foldr (fun b x => b.toNat + 2*x) 0
def gen (j : Nat) := (List.range 8).foldl
  (fun p i => if j.testBit i then p ^^^ basis[i]! else p) 0
def weight (p : Nat) := ((List.range 9).filter fun i => (p >>> (2*i)) &&& 3 != 0).length
def total (p : Plan) := ((p.checks.map gen).map weight).sum
def peak (p : Plan) := ((p.checks.map gen).map weight).foldl max 0
def sym (e p : Nat) : Bool :=
  let q := (((e &&& 87381) <<< 1) ||| ((e >>> 1) &&& 87381)) &&& p
  ((List.range 18).filter (q.testBit ·)).length % 2 == 1
def observe (p : Plan) (e : Nat) := joinBits (p.checks.map fun j => sym e (gen j))
-- Each Nat stores a binary signal at all input words, with bit x for word x.
-- A single row partitions its inputs into positive and negative terms.
def masks (m : Nat) := (List.range m).map fun i =>
  (((1 <<< (2^m)) - 1 : Nat) / ((1 <<< (2^i)) + 1)) <<< (2^i)
def disjointIndices (n : Nat) (r : Row) :=
  let I := r.1 ++ r.2
  I.length == I.eraseDups.length && I.all (· <= n)
-- Seen at least once, at least twice, and at least three times.
def counts (src : List Nat) (idx : List Nat) : Nat × Nat × Nat :=
  idx.foldl (fun (a,b,c) i =>
    let x := src[i]!
    (a ||| x,b ||| (a &&& x),c ||| (b &&& x))) (0,0,0)
def neuron (src : List Nat) (r : Row) : Bool × Nat :=
  let (a,b,c) := counts src r.1
  let (x,y,z) := counts src r.2
  let ok := c == 0 && z == 0 && b &&& x == b
  (ok, ((a ^^^ (a &&& x)) ||| (b ^^^ (b &&& y))))
def run (p : Plan) : Bool × List Nat :=
  let m := p.checks.length
  let ones : Nat := (1 <<< (2^m)) - 1
  p.layers.foldl (fun (ok,src) rows =>
    let t := rows.map (neuron (src ++ [ones]))
    (ok && rows.all (disjointIndices src.length) && t.all Prod.fst, t.map Prod.snd))
    (true,masks m)
def readOut (regs : List Nat) (x : Nat) := joinBits (regs.map (·.testBit x))
def allowed : List Nat := [4, 8, 64, 128, 1, 2, 6, 9, 12, 16, 20, 32, 40, 65, 68, 72, 73, 80, 84, 130, 132, 134, 136, 160, 168, 192]
def compact : List Nat := [1, 46, 48, 77, 148, 214]
def order : List (List Nat) := [[1, 4, 2, 5], [0, 6, 4, 5, 7, 8], [0, 1, 3, 5, 7, 8], [0, 3, 1, 4, 2, 8], [0, 1, 3, 4, 6, 7], [0, 4, 6, 2, 3, 7]]
def fixed : List Nat := [2, 134, 32, 168, 20, 80, 1, 73]
def fixedL : List Nat := [0, 0, 0, 4096, 0, 49152, 32768, 0, 0, 12288, 8192, 0, 2048, 0, 0, 0, 0, 64, 1, 0, 49216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 515, 0, 0, 192, 3, 0, 49344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 12800, 0, 0, 0, 12290, 8194, 0, 512, 0, 0, 0, 0, 0, 13, 0, 3072, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524, 0, 0, 776, 0, 0, 15, 0, 49264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 196608, 0, 0, 3328, 65536, 0, 0, 1280, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 520, 0, 0, 780, 0, 0, 11, 0, 49248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 2052, 0, 0, 2304, 0, 0, 5, 0, 13059, 0, 0, 8963, 0, 0, 0, 0, 0, 771, 4867, 0, 0, 196, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 258, 0, 0, 0, 0, 0, 33536, 0, 0, 0, 0, 0, 768, 0, 0, 0, 4096, 0, 49152, 32768, 0, 0, 12288, 8192, 0, 0, 0, 0, 0, 0, 64, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 515, 0, 0, 192, 3, 0, 49344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4098, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 245760, 229376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114688, 98304, 0, 8, 0, 0, 268, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 256, 0, 33024, 0, 0, 0, 35072, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 771, 4867, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768]
def idealQ : List Nat := [0, 9, 6, 2, 80, 192, 4, 32, 136, 4, 128, 16, 64, 68, 32, 12, 20, 8, 64, 8, 130, 4, 64, 80, 8, 32, 16, 68, 4, 20, 80, 4, 32, 32, 16, 128, 32, 32, 16, 128, 32, 16, 32, 128, 32, 32, 128, 128, 4, 32, 16, 128, 4, 16, 16, 64, 32, 64, 32, 4, 0, 4, 64, 128]
def ideal : Plan := ⟨List.range 6, [
[([0], [1]), ([6], [2]), ([6], [3, 4]), ([6], [5]), ([1], [0]), ([0, 1], [6]), ([6], [0, 1]), ([2], []), ([3], [4]), ([4], [3]), ([3, 4], [6]), ([5], [])],
[([0, 1], [12]), ([2, 3], [12]), ([4, 1], [12]), ([5, 1], [12]), ([6, 7], [12]), ([0, 7], [12]), ([4, 7], [12]), ([5, 7], [12]), ([6, 1], [12]), ([8, 3], [12]), ([9, 3], [12]), ([10, 3], [12]), ([2, 11], [12]), ([8, 11], [12]), ([9, 11], [12]), ([10, 11], [12])],
[([0, 1], [16]), ([2, 1], [16]), ([3, 1], [16]), ([4, 1], [16]), ([5, 1], [16]), ([6, 1], [16]), ([7, 1], [16]), ([8, 9], [16]), ([0, 9], [16]), ([2, 9], [16]), ([3, 9], [16]), ([4, 9], [16]), ([5, 9], [16]), ([6, 9], [16]), ([7, 9], [16]), ([8, 10], [16]), ([0, 10], [16]), ([2, 10], [16]), ([3, 10], [16]), ([4, 10], [16]), ([5, 10], [16]), ([6, 10], [16]), ([7, 10], [16]), ([8, 11], [16]), ([0, 11], [16]), ([2, 11], [16]), ([3, 11], [16]), ([5, 11], [16]), ([6, 11], [16]), ([7, 11], [16]), ([8, 12], [16]), ([0, 12], [16]), ([2, 12], [16]), ([3, 12], [16]), ([4, 12], [16]), ([5, 12], [16]), ([6, 12], [16]), ([7, 12], [16]), ([8, 13], [16]), ([0, 13], [16]), ([2, 13], [16]), ([3, 13], [16]), ([4, 13], [16]), ([5, 13], [16]), ([6, 13], [16]), ([7, 13], [16]), ([8, 14], [16]), ([0, 14], [16]), ([2, 14], [16]), ([3, 14], [16]), ([4, 14], [16]), ([5, 14], [16]), ([6, 14], [16]), ([7, 14], [16]), ([8, 15], [16]), ([0, 15], [16]), ([2, 15], [16]), ([3, 15], [16]), ([5, 15], [16]), ([6, 15], [16]), ([7, 15], [16])],
[([5, 8, 13, 20, 21, 24, 29, 36, 39, 51, 52, 58, 60], []), ([3, 10, 13, 19, 20, 21, 24, 25, 29, 32, 36, 39, 58, 60], []), ([0, 8, 17, 20, 27, 31, 39, 43, 48, 51, 57], []), ([15, 17, 20, 21, 26, 27, 42, 43, 48, 51, 52, 53], []), ([12, 55], []), ([11, 12, 55, 59], []), ([28, 44, 46, 50, 55, 57, 59], []), ([28, 50, 57], []), ([2, 6, 10, 14, 17, 18, 22, 24, 26, 29, 33, 37, 41, 48, 53, 58, 60], []), ([13, 17, 22, 24, 29, 34, 41, 42, 43, 53, 56, 58, 60], []), ([14, 18, 23, 54], []), ([6, 14, 30, 31, 33, 54], []), ([1, 9, 24, 25, 32, 56, 58], []), ([7, 9, 19, 25, 56, 58, 60], []), ([28, 40, 44, 45, 49, 55, 59], []), ([4, 28, 33, 35, 37, 38, 40, 41, 44, 45, 49, 55, 59], []), ([4, 16, 35, 45, 47, 49], []), ([4, 47, 49], [])]]⟩
def idealOut : List Nat := [11556239119921201728, 11529217539405006864, 586631243989516802, 64229071925870592, 144115188075864064, 4755801206503256064, 5337117403228667904, 580964353004535808, 11566379125527316616, 11853535862799482880, 72057594055262208, 72057641282601088, 2594073402645939204, 11817445422288340224, 4758268511669714944, 4758279128828870688, 2955624694546464, 2814749767106592]
def noisyQ : List Nat := [0, 1, 2, 4, 12, 8, 4, 4, 80, 160, 128, 0, 4, 4, 4, 64, 192, 2, 72, 0, 8, 4, 0, 2, 64, 80, 8, 0, 32, 0, 4, 4, 32, 64, 2, 0, 0, 4, 0, 32, 160, 128, 16, 0, 64, 0, 0, 0, 128, 16, 8, 0, 128, 0, 0, 128, 4, 64, 4, 0, 80, 0, 4, 128, 0, 1, 0, 0, 0, 32, 0, 16, 16, 2, 32, 0, 16, 0, 0, 0, 64, 128, 16, 0, 32, 0, 0, 16, 32, 128, 32, 0, 128, 0, 0, 16, 32, 16, 16, 0, 0, 0, 0, 128, 128, 0, 32, 0, 16, 0, 0, 0, 32, 64, 32, 0, 32, 0, 0, 0, 0, 2, 0, 0, 64, 0, 16, 0]
def noisy : Plan := ⟨List.range 7, [
[([0], [1]), ([2], []), ([7], [3, 4]), ([7], [5, 6]), ([0, 1], [7]), ([7], [2]), ([3], [4]), ([1], [0]), ([7], [0, 1]), ([4], [3]), ([3, 4], [7]), ([5], [6]), ([6], [5]), ([5, 6], [7])],
[([0, 1], [14]), ([2, 3], [14]), ([4, 1], [14]), ([0, 5], [14]), ([6, 3], [14]), ([7, 5], [14]), ([8, 1], [14]), ([9, 3], [14]), ([8, 5], [14]), ([10, 3], [14]), ([2, 11], [14]), ([6, 11], [14]), ([9, 11], [14]), ([10, 11], [14]), ([7, 1], [14]), ([2, 12], [14]), ([6, 12], [14]), ([9, 12], [14]), ([10, 12], [14]), ([2, 13], [14]), ([6, 13], [14]), ([9, 13], [14]), ([10, 13], [14])],
[([0, 1], [23]), ([2, 1], [23]), ([3, 4], [23]), ([5, 4], [23]), ([6, 4], [23]), ([3, 7], [23]), ([5, 7], [23]), ([6, 7], [23]), ([2, 7], [23]), ([8, 9], [23]), ([3, 9], [23]), ([5, 9], [23]), ([6, 9], [23]), ([2, 9], [23]), ([3, 10], [23]), ([5, 10], [23]), ([2, 10], [23]), ([8, 11], [23]), ([3, 11], [23]), ([5, 11], [23]), ([6, 11], [23]), ([8, 12], [23]), ([3, 12], [23]), ([5, 12], [23]), ([6, 12], [23]), ([2, 12], [23]), ([3, 13], [23]), ([6, 13], [23]), ([14, 13], [23]), ([2, 13], [23]), ([3, 15], [23]), ([0, 15], [23]), ([2, 15], [23]), ([8, 16], [23]), ([3, 16], [23]), ([5, 16], [23]), ([6, 16], [23]), ([8, 17], [23]), ([3, 17], [23]), ([5, 17], [23]), ([6, 17], [23]), ([2, 17], [23]), ([8, 18], [23]), ([3, 18], [23]), ([5, 18], [23]), ([6, 18], [23]), ([2, 18], [23]), ([8, 19], [23]), ([3, 19], [23]), ([5, 19], [23]), ([2, 19], [23]), ([8, 20], [23]), ([5, 20], [23]), ([6, 20], [23]), ([8, 21], [23]), ([3, 21], [23]), ([5, 21], [23]), ([6, 21], [23]), ([3, 22], [23]), ([6, 22], [23]), ([14, 22], [23])],
[([1, 4, 8, 12, 13, 16, 20, 25, 32, 36, 46, 50, 53], []), ([8, 12, 13, 16, 19, 20, 22, 25, 32, 33, 36, 49, 50, 51], []), ([1, 2, 6, 13, 26, 30, 32, 39, 41, 46, 48], []), ([6, 13, 20, 26, 37, 39, 42, 46, 48, 53, 55, 58], []), ([14, 29], []), ([9, 14, 29, 59], []), ([27, 28, 29, 41, 45, 59, 60], []), ([27, 41, 60], []), ([5, 6, 8, 10, 16, 18, 22, 23, 25, 34, 38, 39, 43, 50, 55, 56, 58], []), ([6, 8, 10, 12, 16, 17, 25, 26, 42, 43, 50, 52, 58], []), ([0, 23, 31, 56], []), ([2, 18, 31, 34, 47, 56], []), ([3, 15, 16, 19, 49, 50, 52], []), ([3, 19, 21, 25, 50, 51, 52], []), ([11, 27, 29, 35, 44, 45, 59], []), ([11, 18, 24, 27, 29, 35, 38, 43, 44, 45, 54, 57, 59], []), ([7, 11, 24, 40, 44, 57], []), ([11, 24, 40], [])]]⟩
def noisyOut : List Nat := [334699372619428777178216949354624, 30740527138176013050803229032448, 198229986892070819807386403456, 2669165302226495752515853250107539456, 9223372045444710400, 21267647932558653975684285009947000832, 106338239667899772509344738016275464192, 85070591730389358371907245896911290368, 2689619914552075556745073119650512896, 2658547263341503207968702724038721536, 20769187434139900811058243929374752, 20769266662311859807237875880165888, 91587755866489574263101788783616, 111553252820084223646379924259840, 21267647938748373062730039359090720768, 21355916985964853003701482991137062912, 83076750993840094460205882657472512, 19342813118337666489778176]
def parity (x : Nat) : Bool :=
  let a := x ^^^ (x >>> 16)
  let b := a ^^^ (a >>> 8)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 2)
  (d ^^^ (d >>> 1)).testBit 0
def sign (e g : Nat) := parity ((((e &&& 87381) <<< 1) ||| ((e >>> 1) &&& 87381)) &&& g)
def syndrome (e : Nat) := joinBits (basis.map (sign e))
def ask (c i : Nat) := parity (c &&& i)
def reply (qs : List Nat) (n c flip : Nat) :=
  (List.range n).foldl (fun x j =>
    let i := qs[(1 <<< j)+x]!
    if i != 0 && (ask c i != (flip == j+1)) then x + (1 <<< j) else x) 0
def stabs := (List.range 256).map gen
def admissible (q : List Nat) := q.all fun j => j == 0 || allowed.contains j
def legal := ((List.range 256).filter (fun i => i != 0 && weight (gen i) <= 4))
theorem hardware : legal.all allowed.contains && allowed.all legal.contains &&
    admissible noisyQ && admissible idealQ && admissible fixed &&
    fixed.length == 8 && noisyQ.length == 128 && idealQ.length == 64 := by decide +kernel
theorem idealNetwork : run ideal = (true,idealOut) ∧ ideal.layers.length = 4 := by decide +kernel
theorem noisyNetwork : run noisy = (true,noisyOut) ∧ noisy.layers.length = 4 := by decide +kernel
-- (residual, bit 16 of the history when the fault is in round 3).
def faults (j : Nat) := order[j]!.flatMap fun site =>
  let tail := ((order[j]!.dropWhile (· != site)).drop 1).foldl
    (fun a i => a ||| (gen compact[j]! &&& (3 <<< (2*i)))) 0
  (List.range 15).map fun k =>
    let p := k+1
    let e := (if p.testBit 0 then tail else 0) ^^^ ((p >>> 2) <<< (2*site))
    (e, if j < 4 then sign e (gen compact[4]!) else (j == 4 && p.testBit 1))
def cases := [(0,false),(0,true)] ++ errors.map (fun e => (e,sign e (gen compact[4]!))) ++
  (List.range 6).flatMap faults
def table (e : Nat) (b : Bool) :=
  let c := syndrome e
  let f := joinBits (fixed.map (ask c))
  let dec := fixedL[f+256*b.toNat]!
  stabs.contains (dec ^^^ e)
def recovered (r : Nat × Bool) :=
  let e := r.1
  let c := syndrome e
  stabs.contains (e ^^^ readOut idealOut (reply idealQ 6 c 0)) &&
  stabs.contains (e ^^^ readOut noisyOut (reply noisyQ 7 c 0)) &&
  table e r.2 && table e (sign e (gen compact[4]!))
theorem schedule : order.length == 6 && compact.length == 6 &&
  (List.range 6).all (fun j =>
    let s := order[j]!
    s.eraseDups == s && s.all (· < 9) &&
    s.foldl (fun a i => a ||| (gen compact[j]! &&& (3 <<< (2*i)))) 0 == gen compact[j]!) &&
  cases.length == 539 := by decide +kernel
theorem closingReadout :
  (List.range 8).all (fun j => readOut noisyOut (reply noisyQ 7 0 j) == 0) &&
  (List.range 8).all (fun j => fixedL[1 <<< j]! == 0) := by decide +kernel
theorem allFaults : cases.all recovered = true := by decide +kernel
theorem decoder_exact (x : Nat × Bool) (h : x ∈ cases) : recovered x = true :=
  List.all_eq_true.mp allFaults _ h
end SpaceTime

namespace SpaceTime
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
def masks0 : List Nat := [524248, 493567, 522727, 523836, 481255, 262079, 262040, 471015, 493528, 458226, 458197, 386812, 368380, 479743, 522688, 492007, 469503, 457706, 457677, 261756, 523803, 261723, 493116, 386879, 368447, 522276]
def late : List (Nat × Nat × Nat) := [(5, 3, 13), (5, 2, 1), (3, 0, 5), (4, 1, 12), (5, 2, 12), (5, 0, 4), (4, 6, 9), (5, 6, 8), (5, 7, 8), (4, 1, 8), (5, 2, 8), (2, 5, 12), (3, 8, 12), (1, 5, 4), (3, 8, 4), (3, 1, 4), (5, 0, 5), (2, 5, 8), (5, 6, 4)]
def labels : List Nat := [436, 164, 788, 593, 577, 516, 386, 384, 160, 80, 64, 41, 40, 9, 8, 513, 272, 32, 2]
-- Explicit last-round, zero-history witnesses. Check all later signs and the current ancilla.
def silent (f : Nat × Nat × Nat) :=
  let (j,i,p) := f
  let tail := ((order[j]!.dropWhile (· != i)).drop 1).foldl
    (fun a z => a ||| (gen compact[j]! &&& (3 <<< (2*z)))) 0
  let e := (if p.testBit 0 then tail else 0) ^^^ ((p >>> 2) <<< (2*i))
  let ok := j < 6 && order[j]!.contains i && p > 0 && p < 16 && !(p.testBit 1) &&
    (compact.drop (j+1)).all (fun m => !sign e (gen m))
  if ok then syndrome e else 0
theorem witnesses : late.map silent = labels.map (· % 256) ∧
    (late.map silent).all (· != 0) = true ∧
    allowed.map (fun i => joinBits (labels.map (fun c => !ask c i))) = masks0 := by decide +kernel
-- Each row mask marks the witnesses left invisible. A covering multiset has
-- to hit the highest surviving witness with some row, in any order.
def blocked : Nat → Nat → Bool
| 0, s => s != 0
| k+1, s => s != 0 && masks0.all (fun m => m.testBit s.log2 || blocked k (s &&& m))
def covers (xs : List Nat) (s : Nat) :=
  ∀ j, s.testBit j = true → ∃ m ∈ xs, m.testBit j = false
theorem sound (k s : Nat) (h : blocked k s = true)
    (xs : List Nat) (a : ∀ x ∈ xs, x ∈ masks0) (b : xs.length ≤ k)
    (c : covers xs s) : False := by
  induction k generalizing s xs with
  | zero =>
    have eq : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have nz : s ≠ 0 := by simpa [blocked] using h
    obtain ⟨m,hm,_⟩ := c s.log2 (Nat.testBit_log2 nz)
    simp [eq] at hm
  | succ k ih =>
    simp only [blocked,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨m,hm,hit⟩ := c s.log2 (Nat.testBit_log2 h.1)
    have recu := List.all_eq_true.mp h.2 m (a m hm)
    simp only [hit,Bool.false_or] at recu
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hm
    apply ih _ recu (u ++ v)
    · intro x hx
      apply a
      simp only [List.mem_append,List.mem_cons] at *
      exact hx.imp_right Or.inr
    · simp at b ⊢
      omega
    · intro j hj
      simp only [Nat.testBit_and,Bool.and_eq_true] at hj
      obtain ⟨z,hz,zz⟩ := c j hj.1
      refine ⟨z,?_,zz⟩
      simp only [List.mem_append,List.mem_cons] at *
      have ne : z ≠ m := by intro he; subst z; simp [hj.2] at zz
      exact hz.imp_right (fun e => e.resolve_left ne)
-- The first five queries on the all-zero branch must hit every nonzero
-- witness. Otherwise the last bit can be impersonated by one readout flip.
theorem fiveImpossible : blocked 5 524287 = true := by decide +kernel
theorem adaptiveLower (xs : List Nat) (a : ∀ x ∈ xs, x ∈ masks0)
    (c : covers xs 524287) : 6 ≤ xs.length := by
  apply Nat.le_of_not_gt
  intro h
  exact sound 5 _ fiveImpossible xs a (by omega) c
-- The four witnesses indexed 15 through 18 need two hits each for any
-- fixed list. A single allowed row hits at most one of these four.
def hit (m j : Nat) := (!m.testBit j).toNat
def count (xs : List Nat) (j : Nat) := (xs.map (fun m => hit m j)).sum
theorem exclusive : masks0.all (fun m => hit m 15 + hit m 16 + hit m 17 + hit m 18 ≤ 1) := by decide +kernel
theorem bound (xs : List Nat) (a : ∀ x ∈ xs, x ∈ masks0) :
    count xs 15 + count xs 16 + count xs 17 + count xs 18 ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have z := List.all_eq_true.mp exclusive x (a x (by simp))
    have y := ih (fun v hv => a v (by simp [hv]))
    simp [count] at z y ⊢
    omega
theorem fixedLower (xs : List Nat) (a : ∀ x ∈ xs, x ∈ masks0)
    (c : ∀ j, 15 ≤ j → j < 19 → 2 ≤ count xs j) : 8 ≤ xs.length := by
  have h := bound xs a
  have h1 := c 15 (by decide) (by decide)
  have h2 := c 16 (by decide) (by decide)
  have h3 := c 17 (by decide) (by decide)
  have h4 := c 18 (by decide) (by decide)
  omega
-- Replies to a quiet input can contain any word of Hamming weight <= 1.
-- A nonzero late witness with the same transcript forces an output collision.
def trace (qs : List Nat) (j : Nat) := qs.map fun m => !m.testBit j
def flips (b : List Bool) := (b.map Bool.toNat).sum
theorem countTrace (qs : List Nat) (j : Nat) :
    flips (trace qs j) = count qs j := by simp [trace,flips,count,hit,Function.comp_def]
theorem fixedNecessary (qs : List Nat) (legalRows : ∀ i ∈ qs, i ∈ masks0)
    (out : List Bool → Nat)
    (quiet : ∀ r : List Bool, r.length = qs.length → flips r ≤ 1 → out r = 0)
    (errors : ∀ j, j < 19 → out (trace qs j) ≠ 0) : 8 ≤ qs.length := by
  apply fixedLower qs legalRows
  intro j _ hj
  apply Nat.le_of_not_gt
  intro low
  apply errors j hj
  apply quiet
  · simp [trace]
  · rw [countTrace]; omega
-- qs are the rows selected along the all-zero branch up to, but excluding,
-- its last probe. A witness invisible there necessarily follows that branch.
theorem adaptiveNecessary (qs : List Nat) (legalRows : ∀ i ∈ qs, i ∈ masks0)
    (last : Nat) (out : Bool → Nat)
    (quiet : ∀ b, out b = 0)
    (errors : ∀ j, j < 19 → (∀ m ∈ qs, m.testBit j = true) → out (!last.testBit j) ≠ 0) :
    7 ≤ qs.length + 1 := by
  suffices c : covers qs 524287 by have := adaptiveLower qs legalRows c; omega
  intro j hj
  have h : j < 19 := by
    by_cases p : j < 19
    · exact p
    · have z := Nat.testBit_lt_two_pow (x:=524287) (i:=j)
        (Nat.lt_of_lt_of_le (show 524287 < 2^19 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [z] at hj
  by_cases e : ∃ m ∈ qs, m.testBit j = false
  · exact e
  · have all : ∀ m ∈ qs, m.testBit j = true := by
      intro m hm
      cases eq : m.testBit j with
      | true => rfl
      | false => exact False.elim (e ⟨m,hm,eq⟩)
    exact False.elim (errors j h all (quiet _))
-- Link the compiled network and the checked readout to the exhaustive cases.
theorem compiled (x : Nat × Bool) (h : x ∈ cases) :
    stabs.contains (x.1 ^^^ readOut (run noisy).2 (reply noisyQ 7 (syndrome x.1) 0)) = true := by
  rw [noisyNetwork.1]
  have ok := decoder_exact x h
  simp only [recovered,Bool.and_eq_true] at ok
  exact ok.1.1.2
-- Round 3, row 5, after site 4. Ancilla X spreads to the remaining targets.
theorem noHistoryOnly : silent (5,4,1) = 39 ∧
    ∀ f : Nat → Nat, f 0 = 0 → f 0 ≠ silent (5,4,1) := by
  have h : silent (5,4,1) = 39 := by decide +kernel
  exact ⟨h, fun f hf => by rw [hf,h]; decide⟩
end SpaceTime

namespace SpaceTime.RM
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def X : List Nat := [21845, 26214, 30840, 32640]
def Z : List Nat := [21845, 26214, 30840, 32640, 17476, 20560, 21760, 24672, 26112, 30720]
def sp (xs : List Nat) := xs.foldl (fun s a => s ++ s.map (· ^^^ a)) [0]
def observe15 (e : Nat) := joinBits (X.map (fun g => parity (g &&& e)))
def one := 0 :: (List.range 15).map (fun i => 1 <<< i)
def model : Plan := ⟨List.range 8, [[([8], [0, 1]),
([0], [1]),
([1], [0]),
([0, 1], [8]),
([8], [2, 3]),
([2], [3]),
([3], [2]),
([2, 3], [8]),
([8], [4, 5]),
([4], [5]),
([5], [4]),
([4, 5], [8]),
([8], [6, 7]),
([6], [7]),
([7], [6]),
([6, 7], [8])],[([1, 4], [16]),
([9, 12], [16]),
([2, 4], [16]),
([10, 12], [16]),
([3, 4], [16]),
([11, 12], [16]),
([0, 5], [16]),
([8, 13], [16]),
([1, 5], [16]),
([9, 13], [16]),
([2, 5], [16]),
([10, 13], [16]),
([3, 5], [16]),
([11, 13], [16]),
([0, 6], [16]),
([8, 14], [16]),
([1, 6], [16]),
([9, 14], [16]),
([2, 6], [16]),
([10, 14], [16]),
([3, 6], [16]),
([11, 14], [16]),
([0, 7], [16]),
([8, 15], [16]),
([1, 7], [16]),
([9, 15], [16]),
([2, 7], [16]),
([10, 15], [16]),
([3, 7], [16]),
([11, 15], [16])]]⟩
def target : List Nat := [3533748050272867793501822995611136273846646361963548151047763302293831682, 4294901760, 7067496100545735587003645991222272547693292723927096302095526604587663364, 281470681743360, 14134992201091471174007291982444545095386585447854192604191053209175326728, 18446462598732840960, 28269984402182942348014583964889090190773170895708385208382106418350653456, 1208907372870555465154560, 56539968804365884696029167929778180381546341791416770416764212836701306912, 79226953588444722964369244160, 113079937608731769392058335859556360763092683582833540833528425673402613824, 5192217630372313364192902785269760, 226159875217463538784116671719112721526185367165667081667056851346805227648, 340277174624079928635746076935438991360, 452319750434927077568233343438225443052370734331334163334113702693610455296, 22300404916163702203072254898040929737768960, 904639500869854155136466686876450886104741468662668326668227405387220910592, 1461479336585704387580543296998010371294426562560, 1809279001739708310272933373752901772209482937325336653336454810774441821184, 95779509802480722744478485512061607693151539203932160, 3618558003479416620545866747505803544418965874650673306672909621548883642368, 6277005954415376645782142026518469521778379273268898037760, 7237116006958833241091733495011607088837931749301346613345819243097767284736, 411369862228566123857978459849914418579267864052950501802639360, 14474232013917666482183466990023214177675863498602693226691638486195534569472, 26959535291011309493156476344723991336010898738574164086137773096960, 28948464027835332964366933980046428355351726997205386453383276972391069138944, 1766820104831717178943502833727831496196810259731196417549125097682370560, 57896928055670665928733867960092856710703453994410772906766553944782138277888, 115790322390251417039241401711187164934754157181743688420499462401711837020160]
def weave (x z : Nat) := joinBits ((List.range 15).flatMap fun i => [x.testBit i,z.testBit i])
theorem selfOrthogonal : X.all (fun x => Z.all (fun z => !parity (x &&& z))) := by decide +kernel
theorem generatorRank : ((sp X).drop 1).all (· != 0) = true ∧ ((sp Z).drop 1).all (· != 0) = true := by decide +kernel
theorem distanceWitness : observe15 7 = 0 ∧ (sp Z).contains 7 = false := by decide +kernel
theorem network : run model = (true,target) ∧ model.layers.length = 2 := by decide +kernel
theorem correctsBoth : one.all (fun x => one.all (fun z =>
  readOut target (observe15 x + 16 * observe15 z) == weave x z)) := by decide +kernel
end SpaceTime.RM

-- SPDX-License-Identifier: Apache-2.0
import Init
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace SurfaceFrontier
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
def corrects (p : Plan) (r : List Nat) (e : Nat) :=
  let d := e ^^^ readOut r (observe p e)
  d == 0 || basis.contains d
def clean (p : Plan) (r : List Nat) :=
  readOut r 0 == 0 && (List.range p.checks.length).all (fun i => readOut r (1 <<< i) == 0)
def cert (p : Plan) (m w peakW : Nat) :=
  let (ok,r) := run p
  p.checks.length == m && total p == w && peak p == peakW &&
    p.layers.length == 3 && p.layers.all (fun l => l.length <= 32) &&
    ok && r.length == 18 && clean p r && errors.all (corrects p r)

def six : Plan := ⟨[1, 10, 36, 207, 144, 248], [
[
  ([6], [4, 5]),
  ([4, 5], [6]),
  ([6], [0, 1]),
  ([2, 3], [6]),
  ([6], [2, 3]),
  ([3], [2]),
  ([4], [5]),
  ([0], [1]),
  ([5], [4]),
  ([1], [0]),
  ([2], [3]),
  ([0, 1], [6])],
[
  ([0], []),
  ([1], []),
  ([2, 3], [12]),
  ([2, 4], [12]),
  ([0, 5], [12]),
  ([4, 6], [12]),
  ([7], []),
  ([2, 5], [12]),
  ([4, 7], [12]),
  ([6], []),
  ([4, 8], [12]),
  ([8], []),
  ([9, 10], [12]),
  ([0, 4], [12]),
  ([6, 10], [12]),
  ([11], []),
  ([2], []),
  ([0, 10], [12]),
  ([2, 8], [12]),
  ([0, 11], [12]),
  ([10], []),
  ([1, 4], [12]),
  ([9], []),
  ([4, 9], [12]),
  ([5, 8], [12]),
  ([0, 3], [12])],
[
  ([0, 1, 2], [26]),
  ([1, 2, 3], [26]),
  ([4, 5, 6], [26]),
  ([7, 8, 9], [26]),
  ([6, 10], [26]),
  ([7, 8, 11], [26]),
  ([0, 1, 12], [26]),
  ([1, 12], [26]),
  ([13, 14, 15], [26]),
  ([14, 15, 16], [26]),
  ([10, 15, 17], [26]),
  ([18, 19, 20], [26]),
  ([4, 21, 22], [26]),
  ([1, 7, 23], [26]),
  ([14, 22], [26]),
  ([2, 9, 12], [26]),
  ([22, 24, 25], [26]),
  ([22, 25], [26])]]⟩
def seven : Plan := ⟨[1, 73, 18, 214, 4, 32, 184], [
[
  ([3], [2]),
  ([7], [6]),
  ([2], [3]),
  ([6], []),
  ([7], [0, 1]),
  ([4], [5]),
  ([2, 3], [7]),
  ([7], [4, 5]),
  ([1], [2]),
  ([2], [1]),
  ([0], [3]),
  ([1], [0]),
  ([0], [1]),
  ([7], [2, 3]),
  ([5], [4]),
  ([0, 1], [7])],
[
  ([0, 1], [16]),
  ([2, 3], [16]),
  ([4, 5], [16]),
  ([6, 7], [16]),
  ([2, 5], [16]),
  ([3, 4], [16]),
  ([1, 8], [16]),
  ([3, 9], [16]),
  ([7, 10], [16]),
  ([7, 11], [16]),
  ([7, 12], [16]),
  ([1, 2], [16]),
  ([0, 3], [16]),
  ([13, 14], [16]),
  ([1, 15], [16]),
  ([4, 6], [16]),
  ([13, 15], [16]),
  ([1, 14], [16]),
  ([3, 7], [16]),
  ([12, 13], [16]),
  ([1, 12], [16]),
  ([1, 6], [16]),
  ([4, 7], [16]),
  ([4, 14], [16]),
  ([11, 13], [16])],
[
  ([0, 1, 2], [25]),
  ([3, 4, 5], [25]),
  ([6, 7, 8], [25]),
  ([1, 9, 10], [25]),
  ([0, 10], [25]),
  ([0, 9, 10], [25]),
  ([2, 11, 12], [25]),
  ([2, 12], [25]),
  ([3, 13, 14], [25]),
  ([15, 16, 17], [25]),
  ([17, 18, 19], [25]),
  ([5, 13, 20], [25]),
  ([1, 21, 22], [25]),
  ([1, 12, 22], [25]),
  ([11, 23], [25]),
  ([0, 11, 23], [25]),
  ([17, 18, 24], [25]),
  ([17, 24], [25])]]⟩
def eight : Plan := ⟨[32, 168, 1, 134, 84, 16, 2, 73], [
[
  ([8], [0, 1]),
  ([4], [5]),
  ([5], [4]),
  ([3], [2]),
  ([8], [6, 7]),
  ([8], [2, 3]),
  ([4, 5], [8]),
  ([8], [4, 5]),
  ([7], [6]),
  ([2], [3]),
  ([6], [7]),
  ([0, 1], [8]),
  ([2, 3], [8]),
  ([6, 7], [8]),
  ([1], [0]),
  ([0], [1])],
[
  ([0, 1], [16]),
  ([0, 2], [16]),
  ([3, 4], [16]),
  ([5, 6], [16]),
  ([2, 3], [16]),
  ([0, 4], [16]),
  ([7, 8], [16]),
  ([2, 4], [16]),
  ([0, 9], [16]),
  ([5, 8], [16]),
  ([4, 9], [16]),
  ([5, 10], [16]),
  ([0, 7], [16]),
  ([6, 11], [16]),
  ([12, 13], [16]),
  ([4, 5], [16]),
  ([7, 14], [16]),
  ([7, 15], [16]),
  ([5, 11], [16]),
  ([9, 15], [16]),
  ([4, 7], [16]),
  ([0, 3], [16]),
  ([5, 14], [16]),
  ([7, 10], [16])],
[
  ([0, 1, 2], [24]),
  ([3, 4, 5], [24]),
  ([6, 7, 8], [24]),
  ([1, 9, 10], [24]),
  ([0, 10], [24]),
  ([0, 9, 10], [24]),
  ([0, 1, 11], [24]),
  ([1, 11], [24]),
  ([12, 13, 14], [24]),
  ([13, 14, 15], [24]),
  ([10, 16, 17], [24]),
  ([18, 19, 20], [24]),
  ([21, 22, 23], [24]),
  ([2, 11, 16], [24]),
  ([11, 17], [24]),
  ([2, 11, 17], [24]),
  ([9, 16, 17], [24]),
  ([9, 17], [24])]]⟩
theorem checks_six : cert six 6 34 6 = true := by decide +kernel
theorem checks_seven : cert seven 7 32 6 = true := by decide +kernel
theorem checks_eight : cert eight 8 32 4 = true := by decide +kernel
theorem recover (p : Plan) (m w h : Nat) (hc : cert p m w h = true)
    (e : Nat) (he : e ∈ errors) :
    let d := e ^^^ readOut (run p).2 (observe p e)
    d = 0 ∨ d ∈ basis := by
  have ha : errors.all (corrects p (run p).2) = true := by
    unfold cert at hc
    exact (Bool.and_eq_true_iff.mp hc).2
  simpa [corrects] using List.all_eq_true.mp ha e he
theorem ignore_flip (p : Plan) (m w h : Nat) (hc : cert p m w h = true)
    (i : Nat) (hi : i < p.checks.length) : readOut (run p).2 (1 <<< i) = 0 := by
  have ha : clean p (run p).2 = true := by
    unfold cert at hc
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  exact of_decide_eq_true (by
    simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2 i (List.mem_range.mpr hi))
#print axioms checks_six
#print axioms checks_seven
#print axioms checks_eight
#print axioms recover
#print axioms ignore_flip
end SurfaceFrontier

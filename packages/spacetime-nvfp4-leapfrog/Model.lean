-- SPDX-License-Identifier: Apache-2.0
import Init
namespace SpaceTime
abbrev Row := List Nat × List Nat
abbrev Net := List (List Row)
abbrev Event := Nat × Nat
abbrev Batch := List Event × List Nat
def basis : List Nat := [2600,41600,130,133120,325,83200,20,20480]
def checks : List Nat := [32,168,1,134,84,16,2,73]
def order : List (List Nat) :=
  [[4,5,7,8],[4,5,8,6],[1,4,2,5],[0,6,4,7],[0,2,3,4],[0,4,1,3],[3,6,4,7],[1,4,2,8]]
def lastChecks : List Nat := [2,13,16,32,69,129]
def combine (j : Nat) : List Nat → Nat
  | [] => 0
  | i::is => (if j.testBit i then basis[i]! else 0) ^^^ combine j is
def gen (j : Nat) := combine j (List.range 8)
def errors (n : Nat) := (List.range n).flatMap (fun i => [1,2,3].map (· <<< (2*i)))
def bits (bs : List Bool) := bs.foldr (fun b x => b.toNat + 2*x) 0
def sym (e p : Nat) : Bool :=
  let q := (((e &&& 357913941) <<< 1) ||| ((e >>> 1) &&& 357913941)) &&& p
  let b := q ^^^ (q >>> 16)
  let c := b ^^^ (b >>> 8)
  let d := c ^^^ (c >>> 4)
  let f := d ^^^ (d >>> 2)
  (f ^^^ (f >>> 1)).testBit 0
def syn (ps : List Nat) (e : Nat) := bits (ps.map (sym e))
def surface (e : Nat) := syn (checks.map gen) e
def terminal (e : Nat) := syn (lastChecks.map gen) e
def tailKey (h e : Nat) := terminal e + 64*(h.testBit 19).toNat + 128*(h.testBit 23).toNat
def support (p : Nat) := (List.range 9).filter fun i => (p >>> (2*i)) &&& 3 != 0
def geometry : Bool :=
  checks.length == 8 && order.length == 8 &&
  (checks.zip order).all fun (i,qs) =>
    let s := support (gen i)
    qs.length == s.length && s.all qs.contains
-- Error after the controlled gate. Ancilla X spreads to the suffix.
-- Ancilla Z flips this measurement. All later checks see the final frame.
def hook (j q tail ad : Nat) : Event :=
  let a := ad / 4
  let e := ((ad % 4) <<< (2*q)) ^^^ (if a.testBit 0 then tail else 0)
  let full := surface e * 65793
  (((full >>> (j+1)) <<< (j+1)) + ((a/2) <<< j),e)
def gates (j p : Nat) : List Nat → List Event
  | [] => []
  | q::qs =>
    let rest := p ^^^ (p &&& (3 <<< (2*q)))
    ((List.range 15).map fun i => hook j q rest (i+1)) ++ gates j rest qs
def events : List Event :=
  [(0,0)] ++ ((List.range 24).map fun i => (1 <<< i,0)) ++
  (List.range 3).flatMap fun r =>
    ((errors 9).map fun e => (((surface e * 65793 >>> (8*r)) <<< (8*r)),e)) ++
    (List.range 8).flatMap fun i => gates (8*r+i) (gen checks[i]!) order[i]!

-- One bit per input vector. Threshold > 0 with at most two terms of
-- each sign active, so every parenthesization stays inside [-2,2].
def counts (src : List Nat) (idx : List Nat) : Nat × Nat × Nat :=
  idx.foldl (fun (a,b,c) i =>
    let x := src[i]!
    (a ||| x,b ||| (a &&& x),c ||| (b &&& x))) (0,0,0)
def neuron (src : List Nat) (r : Row) : Bool × Nat :=
  let (a,b,c) := counts src r.1
  let (x,y,z) := counts src r.2
  let I := r.1 ++ r.2
  (c == 0 && z == 0 && I.length == I.eraseDups.length && I.all (· < src.length),
   (a ^^^ (a &&& x)) ||| (b ^^^ (b &&& y)))
def planes (n : Nat) (xs : List Nat) :=
  (List.range n).map fun i => bits (xs.map fun x => x.testBit i)
def run (net : Net) (n : Nat) (xs : List Nat) : Bool × List Nat :=
  let ones := (1 <<< xs.length) - 1
  net.foldl (fun (ok,src) layer =>
    let w := layer.map (neuron (src ++ [ones]))
    (ok && w.all Prod.fst, w.map Prod.snd)) (true,planes n xs)
def readOut (xs : List Nat) (j : Nat) := bits (xs.map (·.testBit j))
def size (n : Nat) (net : Net) := (net.foldl (fun (k,b) l =>
  (l.length,b+((l.length+15)/16)*(k/64+1)*576)) (n,0)).2
end SpaceTime

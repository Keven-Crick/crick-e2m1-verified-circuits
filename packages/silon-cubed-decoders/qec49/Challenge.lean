module
-- Copyright 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
public import Init

@[expose] public section
namespace Shor49
abbrev Row := List (Nat × Int)
abbrev Tile := List Row

-- Sparse rows are the signed, nonzero columns of a physical 16 by 64 tile.
def validRow (lo : Nat) : Row → Bool
  | [] => true
  | (c,w)::t => lo ≤ c && c < 64 && (w == 1 || w == -1) && validRow (c+1) t
def valid (m : Tile) := m.length == 16 && m.all (validRow 0)

def bit (x i : Nat) := x >>> i % 2
def dot (v : Nat) (a : Int) : Row → Int × Bool
  | [] => (a,true)
  | (c,w)::t =>
    let z := a + w * (bit v c : Int)
    let q := dot v z t
    (q.1, -2 ≤ z && z ≤ 2 && q.2)
def layer (v : Nat) : Tile → Nat × Bool
  | [] => (0,true)
  | r::t =>
    let a := dot v 0 r
    let q := layer v t
    (2*q.1 + if 0 < a.1 then 1 else 0, q.2 && a.2)

-- Insert a unit rail after j bits, then move the window into its own columns.
def rail (x j : Nat) := x % (1 <<< j) + (1 <<< j) + ((x >>> j) <<< (j+1))
def run (m : Tile) (s : Nat) :=
  let a := layer (rail s 3) m
  let b := layer (rail a.1 2 <<< 7) m
  let c := layer (rail b.1 3 <<< 20) m
  let d := layer (c.1 <<< 33) m
  let e := layer (d.1 <<< 42) m
  (e.1, a.1 < 4096 && b.1 < 4096 && c.1 < 512 && d.1 < 8192 && e.1 < 128 &&
    a.2 && b.2 && c.2 && d.2 && e.2)

-- Seven row words in physical order. Bit 0 of each row is the star center.
abbrev Idx := Fin 7
structure Pauli where
  x : Idx → Fin 128
  z : Idx → Fin 128
def sum7 (x : Idx → Nat) := x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6
def count (n : Nat) := sum7 fun i => bit n i.val
def mass (x z : Nat) := sum7 fun i => max (bit x i.val) (bit z i.val)
def wt (p : Pauli) := sum7 fun i => mass (p.x i).val (p.z i).val
def phase (p : Pauli) := sum7 fun i => (count (p.z i).val % 2) <<< i.val
def star (x : Nat) := (x >>> 1) ^^^ ((x % 2)*63)
structure Observation where
  row : Idx → Nat
  outer : Nat
def syndrome (p : Pauli) : Observation :=
  ⟨fun i => star (p.x i).val, star (phase p)⟩
-- Frame (X rows, Z-row parities). Apply each phase bit on column 0.
-- Equal frames differ by products of within-row Z pairs.
structure Frame where
  row : Idx → Nat
  outer : Nat
def canonical (p : Pauli) : Frame := ⟨fun i => (p.x i).val,phase p⟩
def correct (m : Tile) (s : Observation) : Frame :=
  ⟨fun i => (run m (s.row i)).1,(run m s.outer).1⟩
def Goal (m : Tile) : Prop :=
  valid m = true ∧
  (∀ s : Nat, s < 64 → (run m s).2 = true) ∧
  (∀ p : Pauli, wt p ≤ 3 → correct m (syndrome p) = canonical p)
end Shor49
end

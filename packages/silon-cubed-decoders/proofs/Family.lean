-- Copyright 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
import Init

namespace Repetition
def b (x : Bool) : Int := if x then 1 else 0
def gate (x y z : Bool) : Bool := decide (0 < b x - 1 + b y + b z)
theorem exactGate : ∀ x y z : Bool,
    -2 ≤ b x ∧ b x ≤ 2 ∧ -2 ≤ b x - 1 ∧ b x - 1 ≤ 2 ∧
    -2 ≤ b x - 1 + b y ∧ b x - 1 + b y ≤ 2 ∧
    -2 ≤ b x - 1 + b y + b z ∧ b x - 1 + b y + b z ≤ 2 ∧
    gate x y z = ((x && y) || (x && z) || (y && z)) := by decide

def wt : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 1 else 0) + wt xs
-- Each row is one biased threshold. Share all cells with the same suffix and index.
def ge : List Bool → Nat → Bool
  | _,0 => true
  | [],_+1 => false
  | x::xs,k+1 => gate (ge xs k) (ge xs (k+1)) x

theorem counter (xs : List Bool) (k : Nat) : ge xs k = true ↔ k ≤ wt xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [ge,wt]
  | cons x xs ih =>
    cases k with
    | zero => simp [ge]
    | succ k =>
      have h := (exactGate (ge xs k) (ge xs (k+1)) x).2.2.2.2.2.2.2.2
      rw [ge,h]
      cases x <;> simp [wt,ih] <;> omega

def diff (x y : Bool) := (x && !y) || (y && !x)
def star (c : Bool) (xs : List Bool) := xs.map (diff c)
theorem flipped (xs : List Bool) : wt (star true xs) + wt xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change wt (xs.map (diff true)) + wt xs = xs.length at ih
    cases x <;> simp [star,wt,diff] at * <;> omega
theorem twice (c : Bool) (xs : List Bool) : star c (star c xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change star c (star c (a::xs)) = _
    change (diff c (diff c a)) :: star c (star c xs) = _
    rw [ih];cases a <;> cases c <;> rfl
def decode (t : Nat) (s : List Bool) :=
  let c := ge s (t+1)
  c :: star c s

theorem recover (t : Nat) (c : Bool) (xs : List Bool)
    (length : xs.length = 2*t) (w : wt (c::xs) ≤ t) :
    decode t (star c xs) = c::xs := by
  have lead : ge (star c xs) (t+1) = c := by
    cases c with
    | false =>
      have eq : star false xs = xs := by
        have h : diff false = id := by funext x; cases x <;> rfl
        simp [star,h]
      rw [eq]
      have h : ¬ (ge xs (t+1) = true) := by
        rw [counter]; simp [wt] at w; omega
      cases g : ge xs (t+1) <;> simp_all
    | true =>
      rw [counter]
      simp [wt] at w
      have h := flipped xs
      omega
  unfold decode
  rw [lead]; exact congrArg (List.cons c) (twice c xs)

-- Per word of length n+1, compute n indices at n successive layers,
-- plus two directed differences and one OR per nonpivot bit.
def gates (n : Nat) := n*n + 3*n
-- A dense table with one standalone entry for *each* local address, even
-- after within-block factorization. The next inequality deliberately counts
-- entries versus threshold rows, not physical byte costs.
theorem step (n : Nat) (h : n ≥ 4) : 3*gates (n+1) ≤ 5*gates n := by
  have a := Nat.mul_le_mul_left n h
  simp only [gates,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
  omega
theorem margin (k : Nat) : 2*(2^k)*gates (12+4*k) ≤ 2^(12+4*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let n := 12+4*k
    have bound : gates (n+4) ≤ 8 * gates n := by
      have a := step n (by unfold n;omega)
      have b' := step (n+1) (by omega)
      have c := step (n+2) (by omega)
      have d := step (n+3) (by omega)
      change 3*gates (n+2) ≤ 5*gates (n+1) at b'
      change 3*gates (n+3) ≤ 5*gates (n+2) at c
      change 3*gates (n+4) ≤ 5*gates (n+3) at d
      omega
    have m := Nat.mul_le_mul_left (2*2^(k+1)) bound
    rw [show 12 + 4 * (k+1) = n+4 by unfold n;omega, Nat.pow_add 2 n 4]
    refine Nat.le_trans m ?_
    rw [Nat.pow_succ]
    change 2 * (2^k * 2) * (8 * gates n) ≤ 2^n * 16
    have q := Nat.mul_le_mul_right 16 ih
    rw [← Nat.mul_assoc 2 (2^k), Nat.mul_assoc (2 * 2^k), ← Nat.mul_assoc 2 8]
    rw [Nat.mul_comm (2*8) (gates n), ← Nat.mul_assoc]
    exact q
#print axioms recover
#print axioms margin
end Repetition

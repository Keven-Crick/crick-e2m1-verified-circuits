-- SPDX-License-Identifier: Apache-2.0
import Networks
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
namespace SpaceTime
def pivot (e : Nat) := bits ([3,13,1,17,0,10,4,12].map e.testBit)
def isBad (x y : Nat) : Bool := gen (pivot (x ^^^ y)) != x ^^^ y
theorem leftInv : (List.range 256).all (fun j => pivot (gen j) == j) = true := by decide +kernel
def ambiguousPairs := ambiguous.zip collisions
theorem examples : ambiguous.length = 30 ∧ ambiguous.Nodup ∧
    collisions.length = ambiguous.length ∧
    (ambiguousPairs.all fun (h,x,y) =>
      events.contains (h,x) && events.contains (h,y) && isBad x y) = true := by
  decide +kernel
theorem distinct : hidden.length = 33 ∧
    (hidden.all fun e => events.contains (0,e)) = true ∧
    hidden.Pairwise (fun x y => isBad x y = true) := by decide +kernel

theorem swap (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]
theorem linear (i j : Nat) (xs : List Nat) :
    combine i xs ^^^ combine j xs = combine (i ^^^ j) xs := by
  induction xs with
  | nil => simp [combine]
  | cons k ks ih =>
    simp only [combine, Nat.testBit_xor, ← ih]
    cases i.testBit k <;> cases j.testBit k <;>
      simp [Nat.xor_assoc, Nat.xor_comm, swap, Nat.xor_self]
theorem incompatible (x y c : Nat) (bad : isBad x y = true)
    (a : ∃ j < 256, x ^^^ c = gen j) (b : ∃ j < 256, y ^^^ c = gen j) : False := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  have hx : i ^^^ j < 256 := Nat.xor_lt_two_pow (n:=8) hi hj
  have zz : gen i ^^^ gen j = gen (i ^^^ j) := linear _ _ _
  have h : x ^^^ y = gen (i ^^^ j) := by
    rw [← zz, ← ei, ← ej, Nat.xor_assoc, Nat.xor_comm y c, ← Nat.xor_assoc c,
        Nat.xor_self, Nat.zero_xor]
  have inv := eq_of_beq (List.all_eq_true.mp leftInv _ (List.mem_range.mpr hx))
  unfold isBad at bad
  rw [h,inv] at bad
  simp at bad
-- Even arbitrary side information with at most 32 possible transcripts fails.
theorem needSix (side : Event → Nat) (dec : Nat → Nat → Nat)
    (small : ∀ p ∈ events, side p < 32)
    (exactRecovery : ∀ p ∈ events, ∃ j < 256, p.2 ^^^ dec p.1 (side p) = gen j) : False := by
  have occurs : ∀ e ∈ hidden, (0,e) ∈ events := fun e he =>
    List.contains_iff_mem.mp (List.all_eq_true.mp distinct.2.1 e he)
  let codes := hidden.map fun e => side (0,e)
  have nd : codes.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct.2.2
    intro x y hx hy bad same
    have p := exactRecovery (0,x) (occurs x hx)
    have q := exactRecovery (0,y) (occurs y hy)
    change side (0,x) = side (0,y) at same
    rw [same] at p
    exact incompatible x y (dec 0 (side (0,y))) bad p q
  have sub : codes ⊆ List.range 32 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (small (0,x) (occurs x hx))
  have t := nd.length_le_of_subset sub
  rw [show codes.length = 33 from by simp only [codes, List.length_map,distinct.1],List.length_range] at t
  exact absurd t (by decide)
#print axioms needSix
#print axioms examples
end SpaceTime

-- SPDX-License-Identifier: Apache-2.0
import Frontier
namespace SurfaceFrontier
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def original : Plan := ⟨[1,2,4,8,16,32,64,128], []⟩
def S := 0 :: errors.map (observe original)
def D := S.flatMap fun x => S.map fun y => x ^^^ y
def subspace : List Nat := (List.range 256).filter fun x => x &&& 12 == 0
theorem contained : subspace.all (D.contains ·) = true := by decide +kernel
theorem pairs : subspace.Pairwise (fun a b => a ≠ b ∧ a ^^^ b ∈ subspace) := by
  decide +kernel
theorem cancel (x y : Nat) (h : x ^^^ y = 0) : x = y := by
  have t := congrArg (fun z => x ^^^ z) h
  simpa [← Nat.xor_assoc] using t.symm
-- Assumptions are restricted to the eight input bits.
theorem six_necessary (m : Nat) (f : Nat → Nat)
    (range : ∀ x, x < 256 → f x < 2^m)
    (linear : ∀ x y, x < 256 → y < 256 → f (x ^^^ y) = f x ^^^ f y)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) : 6 ≤ m := by
  have small : S.all (· < 256) = true := by decide +kernel
  have hs : ∀ x ∈ S, x < 256 := by
    intro x hx
    simpa using List.all_eq_true.mp small x hx
  have hu : ∀ x ∈ subspace, x < 256 := fun _ h =>
    List.mem_range.mp (List.mem_filter.mp h).1
  have hf : (subspace.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply pairs.imp_of_mem
    intro a b ha hb h e
    have hD : a ^^^ b ∈ D := by
      simpa using List.all_eq_true.mp contained _ h.2
    obtain ⟨x,hx,z⟩ := List.mem_flatMap.mp hD
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp z
    have te := congrArg f eq
    rw [linear x y (hs x hx) (hs y hy),linear a b (hu a ha) (hu b hb),e,Nat.xor_self] at te
    have hxy := inj x hx y hy (cancel _ _ te)
    rw [hxy,Nat.xor_self] at eq
    exact h.1 (cancel _ _ eq.symm)
  have hsub : subspace.map f ⊆ List.range (2^m) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (range a (hu a ha))
  have h := hf.length_le_of_subset hsub
  have hc : subspace.length = 64 := by decide +kernel
  rw [List.length_map,hc,List.length_range] at h
  by_cases h5 : m ≤ 5
  · have q : 2^m ≤ 32 := Nat.pow_le_pow_right (by decide : 2>0) h5
    omega
  · omega
#print axioms six_necessary
end SurfaceFrontier

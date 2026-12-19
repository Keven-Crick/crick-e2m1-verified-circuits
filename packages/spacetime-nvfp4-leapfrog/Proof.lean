-- SPDX-License-Identifier: Apache-2.0
import Networks
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
namespace SpaceTime

def direct (b : Batch) := run front 24 (b.1.map Prod.fst)
def resolved (b : Batch) := run closeNet 8 (b.1.map (fun (h,e) => tailKey h e))
def passes (b : Batch) (entry : (Event × Nat) × Nat) : Bool :=
  let (((h,e),v),i) := entry
  let y := readOut (direct b).2 i
  let z := readOut (resolved b).2 i
  let flag := ambiguous.contains h
  (v < 512) && (v.testBit 8 == flag) && (y.testBit 18 == flag) &&
    (flag || (y == z)) && (e ^^^ z == gen (v%256))
def valid (b : Batch) :=
  (direct b).1 && (resolved b).1 && (direct b).2.length == 19 &&
  (resolved b).2.length == 18 && b.2.length == b.1.length &&
  (b.1.zip b.2).zipIdx.all (passes b)
theorem layout : geometry = true ∧ events.length = 1546 ∧ batches.flatMap Prod.fst = events ∧
    front.length = 5 ∧ closeNet.length = 4 ∧ size 24 front + size 8 closeNet = 17280 := by
  decide +kernel
theorem c0 : valid b0 = true := by decide +kernel
theorem c1 : valid b1 = true := by decide +kernel
theorem c2 : valid b2 = true := by decide +kernel
theorem c3 : valid b3 = true := by decide +kernel
theorem c4 : valid b4 = true := by decide +kernel
theorem c5 : valid b5 = true := by decide +kernel
theorem c6 : valid b6 = true := by decide +kernel
theorem c7 : valid b7 = true := by decide +kernel
theorem c8 : valid b8 = true := by decide +kernel
theorem c9 : valid b9 = true := by decide +kernel
theorem c10 : valid b10 = true := by decide +kernel
theorem c11 : valid b11 = true := by decide +kernel
theorem c12 : valid b12 = true := by decide +kernel
theorem c13 : valid b13 = true := by decide +kernel
theorem c14 : valid b14 = true := by decide +kernel
theorem c15 : valid b15 = true := by decide +kernel
theorem c16 : valid b16 = true := by decide +kernel
theorem c17 : valid b17 = true := by decide +kernel
theorem c18 : valid b18 = true := by decide +kernel
theorem c19 : valid b19 = true := by decide +kernel
theorem c20 : valid b20 = true := by decide +kernel
theorem c21 : valid b21 = true := by decide +kernel
theorem c22 : valid b22 = true := by decide +kernel
theorem c23 : valid b23 = true := by decide +kernel
theorem c24 : valid b24 = true := by decide +kernel
theorem c25 : valid b25 = true := by decide +kernel
theorem c26 : valid b26 = true := by decide +kernel
theorem c27 : valid b27 = true := by decide +kernel
theorem allGood : batches.all valid = true := by
  simp only [batches,List.all_cons,List.all_nil,c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, Bool.and_self]

theorem recovery (b : Batch) (hb : b ∈ batches) (i : Nat) (h : i < b.1.length) :
    ∃ j < 256, b.1[i].2 ^^^ readOut (resolved b).2 i = gen j ∧
      ((readOut (direct b).2 i).testBit 18 = ambiguous.contains b.1[i].1) ∧
      ((readOut (direct b).2 i).testBit 18 = false →
        readOut (direct b).2 i = readOut (resolved b).2 i) := by
  have v := List.all_eq_true.mp allGood b hb
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at v
  have hw := v.1.2
  have idx : i < (b.1.zip b.2).zipIdx.length := by
    rw [List.length_zipIdx, List.length_zip,hw,Nat.min_self]
    exact h
  have t := List.all_eq_true.mp v.2 _ (List.getElem_mem idx)
  rw [List.getElem_zipIdx, List.getElem_zip,Nat.zero_add] at t
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at t
  have hi : i < b.2.length := hw.symm ▸ h
  refine ⟨b.2[i] % 256, Nat.mod_lt _ (by decide), t.2, t.1.1.2, ?_⟩
  intro hf
  rcases t.1.2 with bad|ok
  · rw [t.1.1.2,bad] at hf
    contradiction
  · exact ok
theorem covered (p : Event) (hp : p ∈ events) :
    ∃ b ∈ batches, ∃ (i : Nat) (hi : i < b.1.length), b.1[i] = p := by
  rw [← layout.2.2.1] at hp
  obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
  exact ⟨b,hb,List.mem_iff_getElem.mp hp⟩
def rm : List Nat := [286331153,336860180,356521280,357908480,572662306,673720360,
  713042560,715816960,538976288,570434048,572653568,671098880,673710080,713031680]
def rmRun := run reedMuller 14 ((0::errors 15).map (syn rm))
theorem bonus : rm.length = 14 ∧ (rm.all fun x => rm.all fun y => !(sym x y)) = true ∧
    reedMuller.length = 2 ∧ size 14 reedMuller = 1728 ∧ rmRun.1 = true ∧
    (List.range 46).map (readOut rmRun.2) = (0::errors 15) := by decide +kernel
#print axioms layout
#print axioms recovery
#print axioms bonus
end SpaceTime

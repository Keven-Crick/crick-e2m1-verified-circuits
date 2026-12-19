module
-- Copyright 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
public import Challenge
@[expose] public section
namespace Shor49
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def tile : Tile := [
  [(0,1),(1,1),(7,1),(10,1),(20,1),(21,-1),(23,-1),(26,1),(33,1),(34,1),(35,1),(42,1)],
  [(0,1),(1,1),(3,-1),(7,1),(8,1),(9,-1),(10,1),(21,1),(22,-1),(23,-1),(25,1),(33,-1),(34,-1),(35,-1),(36,1),(43,1),(49,1)],
  [(2,1),(8,1),(9,-1),(10,1),(22,1),(23,-1),(24,1),(33,-1),(34,-1),(35,-1),(37,1),(44,1),(50,1)],
  [(4,1),(5,1),(11,1),(13,1),(27,1),(33,-1),(34,-1),(35,-1),(38,1),(45,1),(51,1)],
  [(3,-1),(4,1),(5,1),(9,-1),(11,1),(12,1),(13,1),(28,1),(33,-1),(34,-1),(35,-1),(39,1),(46,1),(52,1)],
  [(6,1),(9,-1),(12,1),(13,1),(29,1),(33,-1),(34,-1),(35,-1),(40,1),(47,1),(53,1)],
  [(0,1),(14,1),(30,1),(33,-1),(34,-1),(35,-1),(41,1),(48,1),(54,1)],
  [(1,1),(15,1),(31,1),(33,1),(34,1),(35,1),(36,-1)],
  [(2,1),(16,1),(32,1),(33,1),(34,1),(35,1),(37,-1)],
  [(4,1),(17,1),(33,1),(34,1),(35,1),(38,-1)],
  [(5,1),(18,1),(33,1),(34,1),(35,1),(39,-1)],
  [(6,1),(19,1),(33,1),(34,1),(35,1),(40,-1)],
  [(33,1),(34,1),(35,1),(41,-1)],
  [],
  [],
  []]

def checkAll (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => checkAll p n && p n
theorem get {n i : Nat} {p : Nat → Bool} (ok : checkAll p n = true) (lt : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true] at ok
    by_cases e : i = n
    · exact e.symm ▸ ok.2
    · exact ih ok.1 (by omega)

def majority (s : Nat) := (s*2) ^^^ (if count s ≥ 4 then 127 else 0)
def spec (s : Nat) : Bool := (run tile s).2 && (run tile s).1 == majority s
theorem network : checkAll spec 64 = true := by decide +kernel
def okWord (x : Nat) : Bool := star x < 64 && (count x > 3 || majority (star x) == x)
theorem words : checkAll okWord 128 = true := by decide +kernel
theorem localDecode (x : Nat) (h : x < 128) (k : count x ≤ 3) :
    (run tile (star x)).1 = x := by
  have hw := get words h
  simp only [okWord, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hw
  have hn := get network hw.1
  simp only [spec, Bool.and_eq_true, beq_iff_eq] at hn
  exact hn.2.trans (hw.2.resolve_left (by omega))

theorem sum_ge (f : Idx → Nat) (i : Idx) : f i ≤ sum7 f := by
  have en : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  have hi := en i
  unfold sum7
  rcases hi with h|h|h|h|h|h|h <;> rw [h] <;> omega
theorem rowBound (x z : Nat) : count x ≤ mass x z ∧ count z ≤ mass x z := by
  have le {a b : Idx → Nat} (h : ∀ i, a i ≤ b i) : sum7 a ≤ sum7 b :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)
  exact ⟨le (fun _ => Nat.le_max_left _ _),le (fun _ => Nat.le_max_right _ _)⟩
def pack (a b c d e f g : Nat) := a + (b <<< 1) + (c <<< 2) + (d <<< 3) +
  (e <<< 4) + (f <<< 5) + (g <<< 6)
theorem packCheck : ∀ a b c d e f g : Fin 2,
    pack a.val b.val c.val d.val e.val f.val g.val < 128 ∧
      count (pack a.val b.val c.val d.val e.val f.val g.val) =
        a.val + b.val + c.val + d.val + e.val + f.val + g.val := by decide +kernel
theorem phaseBound (p : Pauli) : phase p < 128 ∧ count (phase p) ≤ wt p := by
  let f := fun i : Idx => count (p.z i).val % 2
  have small (i : Idx) : f i < 2 := by unfold f; omega
  let t := fun i : Idx => (⟨f i,small i⟩ : Fin 2)
  have u := packCheck (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  dsimp only [t] at u
  have eq : phase p = pack (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
    change (f 0 <<< 0) + (f 1 <<< 1) + (f 2 <<< 2) + (f 3 <<< 3) +
      (f 4 <<< 4) + (f 5 <<< 5) + (f 6 <<< 6) = _
    rw [Nat.shiftLeft_zero]; rfl
  have h (i : Idx) : f i ≤ mass (p.x i).val (p.z i).val :=
    Nat.le_trans (Nat.mod_le _ _) (rowBound _ _).2
  rw [eq, u.2]
  exact ⟨u.1, Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)⟩

theorem solution : Goal tile := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro s hs
    have e := get network hs
    rw [spec,Bool.and_eq_true] at e
    exact e.1
  · intro p hp
    have hr (i : Idx) : count (p.x i).val ≤ 3 :=
      Nat.le_trans (rowBound _ (p.z i).val).1
        (Nat.le_trans (sum_ge (fun j => mass (p.x j).val (p.z j).val) i) hp)
    have h := phaseBound p
    have rows := funext (fun i => localDecode _ (p.x i).isLt (hr i))
    simp only [correct,canonical,syndrome]
    rw [localDecode _ h.1 (Nat.le_trans h.2 hp), rows]
end Shor49
end

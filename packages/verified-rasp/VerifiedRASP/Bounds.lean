module
public import VerifiedRASP.Simulation
@[expose] public section
namespace VerifiedRASP
set_option maxHeartbeats 1000000
variable {b m l r : Nat} {x y : E} {n : Nat}
structure Bound (b m : Nat) (x : E) : Prop where
  peak : x.peak ≤ b
  size : (val x).natAbs ≤ m
def Within (b m : Nat) (x : Bus n) := ∀ t i, Bound b m (x t i)
theorem Bound.weaken (a : Bound b m x) (h : m ≤ l) : Bound b l x :=
  ⟨a.peak,Nat.le_trans a.size h⟩
theorem addB (a : Bound b l x) (c : Bound b r y) (h : l+r ≤ b) :
    Bound b (l+r) (.add x y) := by
  have k : (val (.add x y)).natAbs ≤ l+r :=
    Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add a.size c.size)
  exact ⟨Nat.max_le.mpr ⟨Nat.le_trans k h,Nat.max_le.mpr ⟨a.peak,c.peak⟩⟩,k⟩
theorem mulB (a : Bound b l x) (c : Bound b r y) (h : l*r ≤ b) :
    Bound b (l*r) (.mul x y) := by
  have k : (val (.mul x y)).natAbs ≤ l*r := by
    change (val x * val y).natAbs ≤ _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul a.size c.size
  exact ⟨Nat.max_le.mpr ⟨Nat.le_trans k h,Nat.max_le.mpr ⟨a.peak,c.peak⟩⟩,k⟩
theorem relB (a : Bound b m x) : Bound b m (.relu x) := by
  have e : (val (.relu x)).natAbs ≤ (val x).natAbs := by
    change (max (val x) 0).natAbs ≤ _; omega
  exact ⟨Nat.max_le.mpr ⟨Nat.le_trans e (Nat.max_le.mp a.peak).1,a.peak⟩,Nat.le_trans e a.size⟩
theorem winB {u v : E} (a : u.peak ≤ b) (c : v.peak ≤ b) (g : Bound b m x) (h : Bound b m y) :
    Bound b m (.win u v x y) := by
  have t : (val (.win u v x y)).natAbs ≤ m ∧ (val (.win u v x y)).natAbs ≤ b := by
    change (if val u ≥ val v then val x else val y).natAbs ≤ m ∧
      (if val u ≥ val v then val x else val y).natAbs ≤ b
    split
    · exact ⟨g.size,(Nat.max_le.mp g.peak).1⟩
    exact ⟨h.size,(Nat.max_le.mp h.peak).1⟩
  exact ⟨Nat.max_le.mpr ⟨t.2,Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨a,c⟩,Nat.max_le.mpr ⟨g.peak,h.peak⟩⟩⟩,t.1⟩
theorem wtB {w : Int} (a : (w/2).natAbs ≤ m) (h : m ≤ b) : Bound b m (.wt w) :=
  ⟨Nat.max_le.mpr ⟨Nat.le_trans a h,Nat.zero_le _⟩,a⟩
theorem litB {w : Int} (a : w.natAbs ≤ m) (h : m ≤ b) : Bound b m (.lit w) :=
  ⟨Nat.max_le.mpr ⟨Nat.le_trans a h,Nat.zero_le _⟩,a⟩
def Small (f : Aff n) := f.a.natAbs ≤ 2 ∧ f.b.natAbs ≤ 2 ∧ f.c.natAbs ≤ 2
theorem rowB {f : Aff n} {x : Wire n → E} (hx : ∀ i, Bound b m (x i))
    (ha : f.a.natAbs ≤ 2) (hb : f.b.natAbs ≤ 2) (hc : f.c.natAbs ≤ 4)
    (room : 8*m+8 ≤ b) : Bound b (2*m+2) (f.dot x) := by
  have a := mulB (wtB (w:=f.a) (m:=1) (by omega) (by omega)) (hx f.i) (by omega)
  have c := mulB (wtB (w:=f.b) (m:=1) (by omega) (by omega)) (hx f.j) (by omega)
  exact (addB (addB a c (by omega)) (wtB (m:=2) (w:=f.c) (by omega) (by omega))
    (by omega)).weaken (by omega)
theorem unitB {x : Wire n → E} {f : Aff n} {w : Int} {us : List (Int × Aff n)}
    (hw : (w/2).natAbs ≤ 1) (a : Bound b l (f.dot x)) (t : Bound b r (ffSum x us))
    (p : 1 ≤ b) (h : l+r ≤ b) : Bound b (l+r) (ffSum x ((w,f)::us)) :=
  (addB (mulB (wtB hw p) (relB a) (by omega)) t (by omega)).weaken (by omega)
theorem ffB {x : Wire n → E} (hx : ∀ i, Bound b m (x i)) (d : Wire n)
    (a : Mode) (f : Aff n) (s : Small f) (room : 8*m+8 ≤ b) :
    Bound b (6*m+4) (ffSum x (eraseUnits d ++ (2,f) :: match a with
      | .linear => [(-2,change f)] | .relu => [] | .clip => [(-2,{f with c := f.c-2})])) := by
  obtain ⟨u,v,w⟩ := s
  have z : Bound b 0 (ffSum x []) := litB (by decide) (Nat.zero_le _)
  have e : Bound b (2*m+2) (ffSum x (match a with
      | .linear => [(-2,change f)] | .relu => [] | .clip => [(-2,{f with c := f.c-2})])) := by
    cases a with
    | relu => exact z.weaken (by omega)
    | linear =>
      have t := rowB (f:=change f) hx (by simp [change]; omega) (by simp [change]; omega) (by simp [change]; omega) room
      exact (unitB (w:=-2) (by decide) t z (by omega) (by omega)).weaken (by omega)
    | clip =>
      have t := rowB (f:={f with c := f.c-2}) hx u v (by dsimp; omega) room
      exact (unitB (w:=-2) (by decide) t z (by omega) (by omega)).weaken (by omega)
  have main := unitB (w:=2) (by decide) (rowB (f:=f) hx u v (by omega) room) e (by omega) (by omega)
  have p : Bound b m ((row d 2).dot x) := by
    exact ⟨(rowB (f:=row d 2) hx (by simp [row]) (by simp [row]) (by simp [row]) room).peak,
      by change (dotV _ _).natAbs ≤ _; rw [vrow]; exact (hx d).size⟩
  have q : Bound b m ((row d (-2)).dot x) := by
    exact ⟨(rowB (f:=row d (-2)) hx (by simp [row]) (by simp [row]) (by simp [row]) room).peak,
      by change (dotV _ _).natAbs ≤ _; rw [vneg,Int.natAbs_neg]; exact (hx d).size⟩
  have low := unitB (w:=2) (by decide) q main (by omega) (by omega)
  exact (unitB (w:=-2) (by decide) p low (by omega) (by omega)).weaken (by omega)
end VerifiedRASP

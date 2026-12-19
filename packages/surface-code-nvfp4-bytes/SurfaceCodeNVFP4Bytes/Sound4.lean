import SurfaceCodeNVFP4Bytes.Sound3
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! The core invariant of the lowering `go`. -/

def reluStep (lv : Nat) (final : Bool) (x : TC) (st : St) : Option (TC × St) :=
  if x.lv.isSome ∧ x.lv ≠ some (lv-1) then none
  else if !final ∧ x.c.all (·.2 ≤ 0) then some (⟨none, []⟩, st)
  else if !final ∧ x.c.all (·.1 == 0) then some (x, st)
  else if !x.c.all (fun p => p.2 == 1 ∨ p.2 == -1) then none
  else match (if final then none else idxOf x.c (layerAt st (lv-1))) with
    | some k => some (⟨some lv, [(k+1, 1)]⟩, st)
    | none => some (⟨some lv, [((layerAt st (lv-1)).length+1, 1)]⟩, setAt (lv-1) (layerAt st (lv-1) ++ [x.c]) st)
theorem go_relu (refs : List TC) (a : E) (lv : Nat) (fin : Bool) (st : St) :
    go refs (.relu a) lv fin st = if lv < 1 ∨ 8 < lv then none else (go refs a (lv-1) false st).bind (fun p => reluStep lv fin p.1 p.2) := by
  cases h : go refs a (lv-1) false st <;> simp only [go, h, Option.bind_none, Option.bind_some] <;> rfl

theorem setAt_oob : ∀ (l : Nat) (v : List Coef) (st : St), st.length ≤ l → setAt l v st = st
  | _, _, [], _ => rfl
  | l, v, x::xs, h => by
    simp only [setAt]; split
    · rename_i hl; simp at hl h; omega
    · simp at h; rw [setAt_oob (l-1) v xs (by omega)]

theorem ext_setAt' (st : St) (l : Nat) (k : Coef) : Ext st (setAt l (layerAt st l ++ [k]) st) := by
  by_cases hl : l < st.length
  · exact ext_setAt st l k hl
  · rw [setAt_oob l _ st (by omega)]; exact Ext.refl st

theorem reluStep_ext {lv : Nat} {fin : Bool} {x : TC} {st : St} {t : TC} {st' : St}
    (h : reluStep lv fin x st = some (t, st')) : Ext st st' := by
  unfold reluStep at h
  split at h; · simp at h
  split at h; · simp at h; rw [← h.2]; exact Ext.refl _
  split at h; · simp at h; rw [← h.2]; exact Ext.refl _
  split at h; · simp at h
  split at h
  · simp at h; rw [← h.2]; exact Ext.refl _
  · simp at h; rw [← h.2]; exact ext_setAt' _ _ _

theorem go_add (refs : List TC) (a b : E) (lv : Nat) (fin : Bool) (st : St) :
    go refs (.add a b) lv fin st = (go refs a lv false st).bind (fun p =>
      (go refs b lv false p.2).bind (fun q => (plus p.1 q.1).bind (fun z => some (z, q.2)))) := by
  simp only [go]; rfl
theorem go_mulwt (refs : List TC) (w : Int) (b : E) (lv : Nat) (fin : Bool) (st : St) :
    go refs (.mul (.wt w) b) lv fin st = if w == -2 then (go refs b lv false st).map (fun p => (neg p.1, p.2)) else none := by
  simp only [go]

theorem go_ext (refs : List TC) : ∀ (e : E) (lv : Nat) (fin : Bool) (st : St) (t : TC) (st' : St),
    go refs e lv fin st = some (t, st') → Ext st st'
  | .lit i, lv, fin, st, t, st', h => by
    simp only [go, Option.map_eq_some_iff] at h; obtain ⟨_, _, e⟩ := h; simp at e; rw [← e.2]; exact Ext.refl _
  | .wt w, lv, fin, st, t, st', h => by
    simp only [go] at h; split at h
    · simp at h; rw [← h.2]; exact Ext.refl _
    · split at h
      · simp at h; rw [← h.2]; exact Ext.refl _
      · simp at h
  | .add a b, lv, fin, st, t, st', h => by
    rw [go_add] at h
    cases ha : go refs a lv false st with
    | none => simp [ha] at h
    | some p =>
      simp only [ha, Option.bind_some] at h
      cases hb : go refs b lv false p.2 with
      | none => simp [hb] at h
      | some q =>
        simp only [hb, Option.bind_some] at h
        cases hz : plus p.1 q.1 with
        | none => simp [hz] at h
        | some z =>
          simp only [hz, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact (go_ext refs a lv false st p.1 p.2 ha).trans (go_ext refs b lv false p.2 q.1 q.2 hb)
  | .mul (.wt w) b, lv, fin, st, t, st', h => by
    rw [go_mulwt] at h; split at h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨p, hp, e⟩ := h; simp at e; rw [← e.2]
      exact go_ext refs b lv false st p.1 p.2 hp
    · simp at h
  | .mul (.lit _) _, _, _, _, _, _, h => by simp [go] at h
  | .mul (.add _ _) _, _, _, _, _, _, h => by simp [go] at h
  | .mul (.mul _ _) _, _, _, _, _, _, h => by simp [go] at h
  | .mul (.relu _) _, _, _, _, _, _, h => by simp [go] at h
  | .mul (.win _ _ _ _) _, _, _, _, _, _, h => by simp [go] at h
  | .relu a, lv, fin, st, t, st', h => by
    rw [go_relu] at h; split at h; · simp at h
    cases ha : go refs a (lv-1) false st with
    | none => simp [ha] at h
    | some p => simp only [ha, Option.bind_some] at h; exact (go_ext refs a (lv-1) false st p.1 p.2 ha).trans (reluStep_ext h)
  | .win _ _ _ _, _, _, _, _, _, h => by simp [go] at h

end LowerL3

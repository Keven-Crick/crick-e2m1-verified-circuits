import SurfaceCodeNVFP4Bytes.Sound7
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-! `lowerL_sound`: the dense integer evaluation of the lowered layers equals the Lean networks. -/

/-- the key table the lowering ends with (before `finish`) -/
def finState (c : Code) (signs : Bool) : Option (List TC × St) := do
  let (h, st4) ← front c signs
  let (z, st7) ← emit h 7 (stages c).2.1 st4
  emit z 8 (stages c).2.2 st7
/-- decidable well-formedness of that table; discharged per network by the kernel -/
def lowerOK (c : Code) (signs : Bool) : Bool :=
  match finState c signs with
  | some (_, K) => layersOK c signs K
  | none => false

theorem lowerL_parts (c : Code) (signs : Bool) (ms : List (List (List Int))) (h : lowerL c signs = some ms) :
    ∃ hh st4 z st7 o st8, front c signs = some (hh, st4) ∧ emit hh 7 (stages c).2.1 st4 = some (z, st7) ∧
      emit z 8 (stages c).2.2 st7 = some (o, st8) ∧ finish c signs o st8 = some ms := by
  unfold lowerL at h
  cases hf : front c signs with
  | none => simp [hf] at h
  | some p =>
    obtain ⟨p1, p2⟩ := p
    rw [hf] at h; change (emit p1 7 (stages c).2.1 p2).bind _ = _ at h
    cases hd : emit p1 7 (stages c).2.1 p2 with
    | none => simp [hd] at h
    | some q =>
      obtain ⟨q1, q2⟩ := q
      rw [hd] at h; change (emit q1 8 (stages c).2.2 q2).bind _ = _ at h
      cases ho : emit q1 8 (stages c).2.2 q2 with
      | none => simp [ho] at h
      | some r => obtain ⟨r1, r2⟩ := r; rw [ho] at h; exact ⟨p1, p2, q1, q2, r1, r2, rfl, hd, ho, h⟩

theorem finState_eq {c : Code} {signs : Bool} {hh : List TC} {st4 : St} {z : List TC} {st7 : St} {o : List TC} {st8 : St}
    (hf : front c signs = some (hh, st4)) (hd : emit hh 7 (stages c).2.1 st4 = some (z, st7))
    (ho : emit z 8 (stages c).2.2 st7 = some (o, st8)) : finState c signs = some (o, st8) := by
  unfold finState; rw [hf]; change (emit hh 7 (stages c).2.1 st4).bind _ = _; rw [hd]; exact ho

theorem tv_unit (V : Nat → List Int) (L j : Nat) : tv V ⟨some L, [(j+1, 1)]⟩ = (V L).getD j 0 := by
  simp [tv, dot_cons, dot_nil, kv]

theorem good_unit (b L j : Nat) (h : b ≤ L) : GoodT b ⟨some L, [(j+1, 1)]⟩ :=
  ⟨fun hn => by simp at hn, List.pairwise_singleton _ _, fun L' hL => by simp at hL; omega⟩

theorem lowerL_sound (c : Code) (signs : Bool) (ms : List (List (List Int))) (h : lowerL c signs = some ms)
    (hok : lowerOK c signs = true) (x : Seq) (hx : signs = true → ∀ j, c.rows.length ≤ j → x j = false) :
    denseEval ms (inputVec c signs x) =
      (List.range (m c + c.rows.length)).map fun i => (bindInput x (net c signs i)).ev id := by
  obtain ⟨hh, st4, z, st7, o, K, hf, hd, ho, hfin⟩ := lowerL_parts c signs ms h
  have hK : layersOK c signs K = true := by unfold lowerOK at hok; rw [finState_eq hf hd ho] at hok; exact hok
  -- finish: the outputs are the unit references, the matrices are `mats`
  unfold finish at hfin
  split at hfin; · simp at hfin
  rename_i hout; have hout : o = outTC c := by simpa using hout
  split at hfin; · simp at hfin
  have hms : ms = mats c signs K := by simpa using hfin.symm
  subst hms
  -- the layer values
  let b := base signs
  let x0 := inputVec c signs x
  let V := vals K b x0
  have hx0len : x0.length = nIn c signs := by simp [x0, inputVec]
  have hx0nn : ∀ y ∈ x0, 0 ≤ y := by
    intro y hy; simp only [x0, inputVec, List.mem_map] at hy; obtain ⟨j, _, rfl⟩ := hy; simp [bv]; split <;> decide
  have hV : HV K V b := vals_HV K b x0
  have hnn : Hnn V := vals_nn K b x0 hx0nn
  have hb7 : b ≤ 7 := by simp [b, base]; split <;> omega
  have hV0 : ∀ l, l ≤ b → V l = x0 := vals_low K b x0
  have e78 := emit_ext z 8 _ st7 o K ho
  have e47 := emit_ext hh 7 _ st4 z st7 hd
  -- dense evaluation = layer-8 values
  have hden : denseEval (mats c signs K) x0 = V 8 := by
    rw [mats_build]
    have := dense_build c signs K x0 hK hx0len (8 - b) b (by simp [b, base]; split <;> omega) (Nat.le_refl _) (V b) rfl
    rw [hV0 b (Nat.le_refl _), hx0len] at this; exact this
  rw [hden]
  -- the stage-input environment of the front
  let envH : Nat → Int := fun j => if signs then bv (x j) else evL (fun j => bv (x j)) (parityStage c j)
  have hfront : ∃ (hl4 : st4.length = 8), hh.length = 8 ∧ ∀ j t, hh[j]? = some t → tv V t = envH j ∧ GoodT b t := by
    cases hs : signs
    · -- full path: the parity stage from the input references
      simp only [front, hs, Bool.false_eq_true, ite_false] at hf
      have href : ∀ j t, (argTC c)[j]? = some t → tv V t = bv (x j) ∧ GoodT b t := by
        intro j t ht
        simp only [argTC, List.getElem?_map, Option.map_eq_some_iff] at ht
        obtain ⟨j', hj', rfl⟩ := ht
        obtain ⟨hjlt, hjeq⟩ := List.getElem?_eq_some_iff.mp hj'
        simp only [List.length_range, List.getElem_range] at hjlt hjeq
        subst hjeq
        refine ⟨?_, good_unit b 0 j (by simp [b, base, hs])⟩
        rw [tv_unit, hV0 0 (Nat.zero_le _)]
        simp [x0, inputVec, nIn, hs, List.getD_eq_getElem?_getD, hjlt]
      have e04 := emit_ext _ 4 _ st0 hh st4 hf
      obtain ⟨hlen, hval⟩ := emit_sound K V b hV hnn hb7 (fun j => bv (x j)) (argTC c) href 4 _ st0 hh st4 hf (by simp [st0]) (e47.trans e78)
      refine ⟨e04.1 ▸ (by simp [st0]), by simpa [stages] using hlen, fun j t ht => ?_⟩
      have hj : j < 8 := by have := (List.getElem?_eq_some_iff.mp ht).1; simp [stages] at hlen; omega
      have hpe : (stages c).1[j]? = some (parityStage c j) := by simp [stages, hj]
      obtain ⟨v, g⟩ := hval j t _ ht hpe
      exact ⟨by simp [envH, hs, v], g⟩
    · -- direct path: the measured signs are the layer-4 inputs
      simp only [front, hs, ite_true, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨by simp [st0], by simp [signTC], fun j t ht => ?_⟩
      simp only [signTC, List.getElem?_map, Option.map_eq_some_iff] at ht
      obtain ⟨j', hj', rfl⟩ := ht
      obtain ⟨hj8, hjeq⟩ := List.getElem?_eq_some_iff.mp hj'
      simp only [List.length_range, List.getElem_range] at hj8 hjeq
      subst hjeq
      by_cases hjr : j < c.rows.length
      · simp only [hjr, ite_true]
        refine ⟨?_, good_unit b 4 j (by simp [b, base, hs])⟩
        rw [tv_unit, hV0 4 (by simp [b, base, hs])]
        simp [envH, x0, inputVec, nIn, hs, List.getD_eq_getElem?_getD, hjr]
      · simp only [hjr, ite_false]
        refine ⟨?_, ⟨fun _ p hp => by simp at hp, List.Pairwise.nil, fun L hL => by simp at hL⟩⟩
        have hxj := hx hs j (by omega)
        show dot [] _ = (if signs then bv (x j) else _)
        rw [hs]; simp [dot_nil, hxj, bv]
  obtain ⟨hl4, _, hrefH⟩ := hfront
  -- detector stage
  let envZ : Nat → Int := fun k => evL envH (detectorStage c k)
  obtain ⟨hzlen, hzval⟩ := emit_sound K V b hV hnn hb7 envH hh hrefH 7 _ st4 z st7 hd hl4 e78
  have hrefZ : ∀ j t, z[j]? = some t → tv V t = envZ j ∧ GoodT b t := by
    intro j t ht
    have hj : j < 2 ^ c.rows.length := by have := (List.getElem?_eq_some_iff.mp ht).1; simp [stages] at hzlen; omega
    exact hzval j t _ ht (by simp [stages, hj])
  -- output stage
  have hl7 : st7.length = 8 := e47.1 ▸ hl4
  obtain ⟨holen, hoval⟩ := emit_sound K V b hV hnn hb7 envZ z hrefZ 8 _ st7 o K ho hl7 (Ext.refl K)
  -- layer-8 length
  have h8len : (V 8).length = m c + c.rows.length := by
    simp only [layersOK, Bool.and_eq_true, beq_iff_eq] at hK
    have : (V 8).length = (K.getD 7 []).length := length_vals_succ K b x0 7 hb7
    rw [this]; exact hK.2
  apply List.ext_getElem (by simp [h8len])
  intro i hi1 hi2
  have hi : i < m c + c.rows.length := by simpa using hi2
  have hot : o[i]? = some ⟨some 8, [(i+1, 1)]⟩ := by rw [hout]; simp [outTC, hi]
  have hre : (stages c).2.2[i]? = some (outputStage c i) := by simp [stages, hi]
  obtain ⟨v, _⟩ := hoval i _ _ hot hre
  rw [tv_unit] at v
  simp only [List.getElem_map, List.getElem_range]
  have hget : (V 8)[i] = (V 8).getD i 0 := by simp [List.getD_eq_getElem?_getD, hi1]
  rw [hget, v]
  -- the semantic side: splice twice / once
  cases hs : signs
  · simp only [net, Bool.false_eq_true, ite_false, assembled, ev_bind, evL_splice]
    simp [envZ, envH, hs]
  · simp only [net, ite_true, fromSigns, ev_bind, evL_splice]
    simp [envZ, envH, hs]

end LowerL3

module
public import NoisySurfaceCodeNVFP4.Compiler
@[expose] public section
namespace NoisySurfaceCodeNVFP4
theorem code_ok (x : Int) (hx : E2M1 x) : encode4 x < 16 ∧ decode4 (encode4 x) = x := by
  simp [E2M1] at hx
  have : x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 ∨ x = 3 ∨ x = -3 ∨ x = 4 ∨ x = -4 ∨
      x = 6 ∨ x = -6 ∨ x = 8 ∨ x = -8 ∨ x = 12 ∨ x = -12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem nearest_below (f a : Nat) (h : a ≤ 2^(f+1)) : nearestMag f a = a := by
  by_cases t : a = 2^(f+1)
  · subst a
    rw [nearestMag, Nat.log2_two_pow,show f + 1 - f = 1 by omega,Nat.pow_one,Nat.pow_succ]
    unfold roundedDiv
    dsimp
    split <;> omega
  have s : a.log2 - f = 0 := by
    by_cases z : a = 0
    · simp [z]
    have : a.log2 < f + 1 := (Nat.log2_lt z).mpr (by omega)
    omega
  rw [nearestMag,s,Nat.pow_zero]
  unfold roundedDiv
  dsimp
  split <;> omega
theorem nearest_exact (f : Nat) : Fixes (nearest f) (2^(f+1)) := by
  intro x hx
  simp only [nearest,nearest_below f _ hx]
  split <;> omega

theorem pair_ok (u v : Int) (hu : E2M1 u) (hv : E2M1 v) :
    pack u v < 256 ∧ decode4 (pack u v % 16) = u ∧ decode4 (pack u v / 16) = v := by
  obtain ⟨a,b⟩ := code_ok u hu
  obtain ⟨c,d⟩ := code_ok v hv
  unfold pack
  rw [show (encode4 u + 16 * encode4 v)%16 = encode4 u by omega,
      show (encode4 u + 16 * encode4 v)/16 = encode4 v by omega]
  exact ⟨by omega,b,d⟩

theorem pack_exact (ws : List Int) (h : ∀ w ∈ ws, E2M1 w) (e : ws.length%2 = 0) :
    (∀ b ∈ packAll ws, b < 256) ∧ unpackAll (packAll ws) = ws ∧
    2*(packAll ws).length = ws.length := by
  match ws with
  | [] => simp [unpackAll,packAll]
  | [u] => contradiction
  | u::v::l =>
    obtain ⟨a,b,c⟩ := pair_ok u v (h _ (by simp)) (h _ (by simp))
    obtain ⟨d,g,t⟩ := pack_exact l (fun w hw => h w (by simp [hw])) (by simp at e; omega)
    rw [packAll]
    refine ⟨by intro i hi; rcases List.mem_cons.mp hi with rfl|k; exact a; exact d _ k,?_,?_⟩
    · change decode4 _ :: decode4 _ :: unpackAll (packAll l) = _
      rw [b,c,g]
    simp only [List.length_cons]; omega

theorem compile_pack_roundtrip (p : CoreRASP) :
    let ws := codes (compile p)
    (∀ b ∈ packAll ws, b < 256) ∧ unpackAll (packAll ws) = ws ∧
    2*(packAll ws).length = ws.length := by
  apply pack_exact _ (fun w h => (compile_wf p w h).2.1)
  induction p with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨op,d,i,j⟩ := u
    unfold codes compile at *
    cases op <;> simp [emit,Layer.codes,ff,Aff.codes,tap] at ih ⊢ <;> omega

theorem format_bounds :
    Fixes (rnd .e2m1) 2 ∧ Fixes (rnd .e4m3) 16 ∧ Fixes (rnd .e5m2) 8 ∧
    Fixes (rnd .bf16) 256 ∧ Fixes (rnd .fp16) 2048 ∧ Fixes (rnd .fp32) 16777216 := by
  refine ⟨?_,nearest_exact 3,nearest_exact 2,nearest_exact 7,nearest_exact 10,nearest_exact 23⟩
  intro x hx
  have t := nearest_exact 1 x (by change x.natAbs ≤ 4; omega)
  rw [rnd,t]; omega

theorem fixes_two (f : Format) : Fixes (rnd f) 2 := by
  obtain ⟨a,b,c,d,e,g⟩ := format_bounds
  intro x h
  cases f
  · exact a x h
  · exact b x (by omega)
  · exact c x (by omega)
  · exact d x (by omega)
  · exact e x (by omega)
  · exact g x (by omega)

theorem compile_rounding_invariant (p : CoreRASP) (a : Bank) (f : Format) :
    run (rnd f) (compile p) a = run id (compile p) a := by
  funext j t
  exact stable _ (fixes_two f) _ (compile_safe p a _ _)

theorem layer_rounding (p : CoreRASP) (a : Bank) (ls rs : E2M1Transformer)
    (h : compile p = ls ++ rs) (f : Format) (t i : Nat) :
    (circuit ls a t i).ev (rnd f) = (circuit ls a t i).ev id :=
  stable _ (fixes_two f) _ (every_layer_safe p a ls rs h t i)

theorem safe_encoding (e : E) (h : Safe e) :
    let w := 2 * e.ev id
    E2M1 w ∧ encode4 w < 16 ∧ decode4 (encode4 w) = w := by
  have u : (e.ev id).natAbs ≤ 2 := by
    induction e with
    | lit => exact h
    | wt => exact h.2
    | add | mul => exact h.2.2
    | relu => exact h.2
    | win a b x y _ _ ix iy =>
      rw [E.ev]; split
      · exact ix h.2.2.1
      · exact iy h.2.2.2
  have k : E2M1 (2 * e.ev id) := by unfold E2M1; simp; omega
  exact ⟨k,code_ok _ k⟩

theorem load_units (us : List (Int × Aff)) (ws : List Int) :
    unitsFrom (us.map fun u => pins u.2) (Layer.codes (.ff 0 us) ++ ws) = some (us,ws) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨w,⟨a,i,b,j,c⟩⟩ := u
    change (unitsFrom (us.map fun u => pins u.2) (Layer.codes (.ff 0 us) ++ ws)).map
      (fun (vs,t) => ((w,reconnect (i,j) a b c)::vs,t)) = _
    rw [ih]; rfl

theorem load_layers (p : E2M1Transformer) : restore (p.map routing) (codes p) = some p := by
  induction p with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | ff d us =>
      change (unitsFrom (us.map fun u => pins u.2) (Layer.codes (.ff 0 us) ++ codes ls)).bind
        (fun (vs,t) => (restore (ls.map routing) t).map (List.cons (.ff d vs))) = _
      rw [load_units]; simp [ih]
    | head d q k v =>
      change (restore (ls.map routing) (codes ls)).map (List.cons (.head d q k v)) = _
      rw [ih]; rfl

theorem packed_boot (p : CoreRASP) :
    boot ((compile p).map routing) (packAll (codes (compile p))) = some (compile p) := by
  rw [boot,(compile_pack_roundtrip p).2.1,load_layers]

theorem packed_sound (p : CoreRASP) (a : Bank) (f : Format) (j t : Nat) :
    (boot ((compile p).map routing) (packAll (codes (compile p)))).map
      (fun net => run (rnd f) net a j t) = some (bv (eval p a j t)) := by
  rw [packed_boot]; simp only [Option.map,compile_rounding_invariant,compile_sound]
end NoisySurfaceCodeNVFP4

module
public import VerifiedRASP.Representation
public import VerifiedRASP.Machine
public import VerifiedRASP.Dyadic
public import VerifiedRASP.Prefix
public import VerifiedRASP.Depth
public import VerifiedRASP.Separation
public section
namespace VerifiedRASP
variable {n : Nat}

theorem compile_append (p q : CoreRASP n) (x : Input n) :
    compile (p ++ q) = compile p ++ compile q ∧ eval (p ++ q) x = eval q (eval p x) := by
  simp [eval,compile]

theorem compile_wf (p : CoreRASP n) : ∀ w ∈ codes (compile p), E2M1 w ∧ w % 2 = 0 := by
  exact wf p

theorem compile_sound (p : CoreRASP n) (x : Input n) : run id (compile p) x = eval p x := by
  exact sound p x

theorem compile_dyadic (p : CoreRASP n) (x : Input n) (t : Nat) (i : Fin n) :
    (circuit (compile p) x t (some i)).exactDy = whole (eval p x t i) := by
  rw [coherent,← sound]
  rfl

theorem compile_prefix (p : CoreRASP n) (x y : Input n) (L : Nat) (h : ∀ t, t < L → x t = y t) :
    ∀ t, t < L → run id (compile p) x t = run id (compile p) y t := by
  rw [sound,sound]
  exact causal p h

theorem compile_rounding_invariant (p : CoreRASP n) (x : Input n) (b L : Nat)
    (tr : TraceBound b L (compile p) x) (r : Int → Int) (fix : Fixes r b) :
    ∀ t, t < L → run r (compile p) x t = eval p x t := by
  rw [← sound]
  intro t ht
  funext i
  exact stable r b fix _ (tr t ht (some i))

theorem compile_bitwise {A : Type} (p : CoreRASP n) (x : Input n) (b L : Nat)
    (tr : TraceBound b L (compile p) x) (m : Machine A) (h : m.exact b) (t : Nat) (ht : t < L) (i : Fin n) :
    (circuit (compile p) x t (some i)).execute m = m.encode (eval p x t i) := by
  rw [← sound]
  exact executable m b h _ (tr t ht (some i))

theorem automatic_certificate (p : CoreRASP n) (x : Input n) (k : Nat) (pos : 1 ≤ k) (h : magnitude k x) :
    (∀ L, TraceBound (budget p k) L (compile p) x) ∧
    (∀ r, Fixes r (budget p k) → run r (compile p) x = eval p x) := by
  exact ⟨fun _ t _ j => auto p pos x h t j,safeEval p pos x h⟩

theorem fp_bounds (r : Int → Int) :
    (Rounds 8 r → Fixes r 256) ∧ (Rounds 11 r → Fixes r 2048) ∧ (Rounds 24 r → Fixes r 16777216) := by
  exact ⟨precision (p:=7) r,precision (p:=10) r,precision (p:=23) r⟩

theorem bf16_limit : ¬ Fits 8 257 := by
  rintro ⟨m,s,h,e⟩
  cases s with
  | zero => simp at e; omega
  | succ t => rw [Int.pow_succ,← Int.mul_assoc] at e; omega

theorem benchmark_budgets : budget (arithmetic false) 1 = 24 ∧ budget (arithmetic true) 1 = 24 ∧
    budget compareBits 1 = 40 ∧ budget runningMax 1 = 80 := by
  decide

theorem benchmark_formats (r : Int → Int) (h : r = id ∨ Rounds 8 r ∨ Rounds 11 r ∨ Rounds 24 r) : Fixes r 80 := by
  rcases h with rfl|a|b|c
  · exact fun _ _ => rfl
  · exact monoFix ((fp_bounds r).1 a) (by decide)
  · exact monoFix ((fp_bounds r).2.1 b) (by decide)
  · exact monoFix ((fp_bounds r).2.2 c) (by decide)

theorem compiled_addition (a b : Bits) (L : Nat) (r : Int → Int) (hr : Fixes r 80) :
    let x := run r (compile (arithmetic false)) (pairIn a b)
    BinaryOut x ∧ unsigned a L + unsigned b L = digits x L + 2^L*x L 6 := by
  rw [arithmeticOK r hr]
  exact ⟨binary a b false,addMath a b L⟩

theorem compiled_comparison (a b : Bits) (L : Nat) (r : Int → Int) (hr : Fixes r 80) :
    let x := run r (compile compareBits) (pairIn a b)
    x L 6 = (if unsigned a L < unsigned b L then 1 else 0) ∧ x L 7 = (if unsigned a L = unsigned b L then 1 else 0) := by
  rw [compareOK r hr]
  exact ⟨(compRow a b L).1.trans (compareMath a b L).1,(compRow a b L).2.trans (compareMath a b L).2⟩

theorem compiled_subtraction (a b : Bits) (L : Nat) (r : Int → Int) (hr : Fixes r 80) :
    let x := run r (compile (arithmetic true)) (pairIn a b)
    BinaryOut x ∧ unsigned a L - unsigned b L = digits x L - 2^L*x L 6 := by
  rw [arithmeticOK r hr]
  exact ⟨binary a b true,subMath a b L⟩

theorem compiled_max (a : Sig (Fin 3)) (t : Nat) (r : Int → Int) (hr : Fixes r 80) :
    run r (compile runningMax) (ternary a) t 4 = ↑(maximum a (t+1)) := by
  rw [maxOK a r hr]
  exact maxRow a t

theorem comparison_upper (a b : Bits) (L : Nat) (e : a L = false) :
    (∀ w ∈ codes [boost,readLT], E2M1 w ∧ w%2=0) ∧ tiny a b L = (if unsigned a L < unsigned b L then 1 else 0) := by
  exact ⟨tinyWF,tinyCorrect a b L e⟩

theorem comparison_spec (a b : Bits) (L : Nat) :
    bval (less (word a b L)) = if unsigned a L < unsigned b L then 1 else 0 := by
  exact wordValue a b L

theorem comparison_heads (c : Bool) : ¬∀ w : List PairBit, w ≠ [] → c = less w := by
  exact noHead c

theorem comparison_depth {R : Type} [LE R] [DecidableLE R] [Std.IsLinearOrder R] [Add R]
    (h : StrictSum R) (out : (AffScore R → Option PairBit) → Bool) :
    ¬∀ w : List PairBit, w ≠ [] → out (oneView w) = less w := by
  exact noOne h out

theorem comparison_width {R : Type} [LE R] [DecidableLE R] [Std.IsLinearOrder R] [Add R] [Mul R] [OfNat R 0]
    (h : Cancellable R) (emb : PairBit → R) (F : R → Scalar R → R) (out : Scalar R → Scalar R → Bool) :
    ¬∀ w : List PairBit, w ≠ [] → twoScalar emb F out w = less w := by
  exact noScalar h emb F out

theorem width_one_obstruction (w b o c : Int) (hw : E2M1 w) (ho' : E2M1 o) :
    ¬ (residual w b o c 0 = 0 ∧ residual w b o c 1 = 24 ∧ residual w b o c 2 = 48) := by
  exact missFive w b o c hw ho'

theorem width_separation (x : Int) : residual 2 0 10 0 x = 4*(x+5*rel x) ∧
    4*(x+5*rel x) = residual 2 0 8 0 x + 2*rel (2*x) := by
  exact ⟨by unfold residual rel; omega,wideFive x⟩

theorem pack_e2m1 (u v : Int) (hu : E2M1 u) (hv : E2M1 v) :
    pack u v < 256 ∧ decode4 (pack u v % 16) = u ∧ decode4 (pack u v / 16) = v := by
  obtain ⟨a,b⟩ := code_ok u hu
  obtain ⟨c,d⟩ := code_ok v hv
  unfold pack
  rw [show (encode4 u + 16*encode4 v)%16 = encode4 u by omega,
      show (encode4 u + 16*encode4 v)/16 = encode4 v by omega]
  exact ⟨by omega,b,d⟩

theorem compile_packed (p : CoreRASP n) :
    ((codes (compile p)).map encode4).map decode4 = codes (compile p) := by
  rw [List.map_map]
  exact List.map_congr_left (fun w h => (code_ok w (compile_wf p w h).1).2) |>.trans (List.map_id _)

theorem compile_nearest (p : CoreRASP n) (x : Input n) (L f : Nat)
    (tr : TraceBound (2^(f+1)) L (compile p) x) :
    ∀ t, t < L → run (nearest f) (compile p) x t = eval p x t := by
  exact compile_rounding_invariant p x _ L tr _ (nearest_exact f)

theorem nearest_formats : Fixes (nearest 7) 256 ∧ Fixes (nearest 10) 2048 ∧
    Fixes (nearest 23) 16777216 ∧ nearest 7 257 = 256 ∧ nearest 7 259 = 260 := by
  exact ⟨nearest_exact 7,nearest_exact 10,nearest_exact 23,by decide,by decide⟩

theorem comparison_width_all_depths {R : Type} [LE R] [DecidableLE R] [Std.IsLinearOrder R] [Add R] [Mul R] [OfNat R 0]
    (h : Cancellable R) (emb : PairBit → R) (fs : List (R → Scalar R → R)) (out : List (Scalar R) → Bool) :
    ¬∀ w : List PairBit, w ≠ [] → out (summaries fs (w.map emb)) = less w := by
  exact noFixed h emb fs out
end VerifiedRASP

module
public import VerifiedRASP.Exact
@[expose] public section
namespace VerifiedRASP
variable {n : Nat}
set_option maxHeartbeats 1000000
def val (e : E) := e.ev id
def readBus (x : Bus n) : Input n := fun t i => val (x t (some i))
def dotV (f : Aff n) (x : Wire n → E) := val (f.dot x)
theorem vd (f : Aff n) (x : Wire n → E) : dotV f x =
    f.a/2 * val (x f.i) + f.b/2 * val (x f.j) + f.c/2 := rfl
theorem vrow (i : Wire n) (x : Wire n → E) : dotV (row i 2) x = val (x i) := by
  rw [vd]; simp [row]
theorem vneg (i : Wire n) (x : Wire n → E) : dotV (row i (-2)) x = -val (x i) := by
  rw [vd]; simp [row]
def EvenForm (f : Aff n) := f.a%2=0 ∧ f.b%2=0 ∧ f.c%2=0
theorem lowerEven (f : Form n) : EvenForm (lower f) := by unfold EvenForm lower; simp
theorem vchange (f : Aff n) (h : EvenForm f) (x : Wire n → E) :
    dotV (change f) x = -dotV f x := by
  unfold EvenForm at h
  rw [vd,vd]; simp only [change]
  rw [show -f.a/2 = -(f.a/2) by omega,show -f.b/2 = -(f.b/2) by omega,show -f.c/2 = -(f.c/2) by omega,
    Int.neg_mul,Int.neg_mul]; omega
theorem vshift (f : Aff n) (x : Wire n → E) :
    dotV {f with c := f.c - 2} x = dotV f x - 1 := by
  rw [vd,vd]; dsimp; omega
theorem half2 (i : Int) : 2*i/2 = i := by omega
theorem vlower (f : Form n) (x : Bus n) (t : Nat) :
    dotV (lower f) (x t) = f.atRow (readBus x t) := by
  rw [vd]; simp only [lower,half2]; rfl
theorem ffcons (x : Wire n → E) (w : Int) (f : Aff n) (us : List (Int × Aff n)) :
    val (ffSum x ((w,f)::us)) = w/2 * rel (dotV f x) + val (ffSum x us) := rfl
theorem ffzero (x : Wire n → E) : val (ffSum x []) = 0 := rfl
theorem writeSim (x : Bus n) (d : Wire n) (m : Mode) (f : Aff n) (h : EvenForm f)
    (t : Nat) (i : Wire n) :
    val (applyLayer x (write d m f) t i) =
    if i = d then m.act (dotV f (x t)) else val (x t i) := by
  by_cases e : i=d
  case neg => simp [applyLayer,write,e]
  subst i
  simp only [write,applyLayer,eraseUnits,ite_true,List.cons_append,List.nil_append]
  change val (x t d) + val (ffSum _ _) = _
  cases m <;> simp only [ffcons,ffzero,vrow,vneg,vchange f h,vshift,Mode.act,
    show (-2:Int)/2 = -1 from rfl,show (2:Int)/2 = 1 from rfl,Int.one_mul,Int.neg_one_mul] <;>
    unfold rel <;> first | omega | (unfold bit; split <;> omega)
def flag (x : Bus n) (k : Fin n) := applyLayer x (write none .clip (row (some k) 2))
theorem signal (x : Bus n) (k : Fin n) (s : Nat) :
    val (flag x k s none) = bit (readBus x s k) := by
  unfold flag; rw [writeSim _ _ _ _ (by unfold EvenForm row; dsimp; decide),vrow]; rfl
theorem pass (x : Bus n) (k j : Fin n) (s : Nat) :
    val (flag x k s (some j)) = readBus x s j := by
  unfold flag; rw [writeSim _ _ _ _ (by unfold EvenForm row; dsimp; decide)]; rfl
def query (n : Nat) : Aff n := ⟨0,none,0,none,2⟩
def key (n : Nat) : Aff n := ⟨4,none,0,none,-2⟩
theorem qOne (x : Wire n → E) : val ((query n).dot x) = 1 := by
  change dotV _ _ = _; rw [vd]; simp [query]
theorem score (x : Bus n) (k : Fin n) (s : Nat) :
    val ((key n).dot (flag x k s)) = 2 * bit (readBus x s k) - 1 := by
  change dotV _ _ = _; rw [vd]; simp only [key,signal]; omega
theorem tourSim (x : Bus n) (k v : Fin n) (q : E) (hq : val q = 1) (s : Nat) :
    let a := tournament (flag x k) q (key n) (row (some v) 2) s
    (val a.1 = 0 ∨ val a.1 = 1) ∧ val a.2 = last (readBus x) k v s := by
  induction s with
  | zero => exact ⟨.inl rfl,rfl⟩
  | succ s ih =>
    let a := tournament (flag x k) q (key n) (row (some v) 2) s
    let sc := E.mul q ((key n).dot (flag x k s))
    have e : val sc = 2 * bit (readBus x s k) - 1 := by
      change val q * val _ = _; rw [hq,Int.one_mul,score]
    have u : val ((row (some v) 2).dot (flag x k s)) = readBus x s v :=
      (vrow _ _).trans (pass x k v s)
    have w (r y : E) : val (.win sc a.1 r y) = if val sc ≥ val a.1 then val r else val y := rfl
    change (val (.win sc a.1 sc a.1) = 0 ∨ val (.win sc a.1 sc a.1) = 1) ∧
      val (.win sc a.1 ((row (some v) 2).dot (flag x k s)) a.2) = _
    change (val a.1 = 0 ∨ val a.1 = 1) ∧ val a.2 = _ at ih
    rw [w,w,u,ih.2,last]
    unfold bit at e
    split at e <;> split <;> omega
theorem simOne (x : Bus n) (i : Instr n) :
    readBus ((emit i).foldl applyLayer x) = step (readBus x) i := by
  funext t j
  cases i with
  | set d m f =>
    change val (applyLayer x (write (some d) m (lower f)) t (some j)) = _
    rw [writeSim _ _ _ _ (lowerEven f),vlower]
    simp [step,readBus]
  | select_last_where d k v =>
    let y := flag x k
    let q := (query n).dot (y t)
    change val (applyLayer y (.head (some d) (query n) (key n) (row (some v) 2)) t (some j)) = _
    simp only [applyLayer,step,Option.some.injEq]
    split
    · change val (y t (some j)) + 1 * val (tournament y q (key n) (row (some v) 2) t).2 = _
      rw [Int.one_mul,(tourSim x k v q (qOne _) t).2,pass]
    exact pass x k j t
theorem sim (p : CoreRASP n) (x : Bus n) :
    readBus ((compile p).foldl applyLayer x) = eval p (readBus x) := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    simp only [compile,List.flatMap_cons,List.foldl_append]
    exact (ih _).trans (congrArg (eval p) (simOne x i))
theorem sound (p : CoreRASP n) (x : Input n) : run id (compile p) x = eval p x := sim p (load x)
end VerifiedRASP

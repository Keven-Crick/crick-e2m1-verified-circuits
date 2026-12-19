module
public import VerifiedRASP.Bounds
@[expose] public section
namespace VerifiedRASP
set_option maxHeartbeats 1000000
variable {n b m : Nat} {x : Bus n}
def growMode (a : Mode) (m : Nat) := match a with | .clip => m | _ => 2*m+1
theorem writeB (hx : Within b m x) (d : Wire n) (a : Mode) (f : Aff n)
    (s : Small f) (e : EvenForm f) (room : 8*m+8 ≤ b) (pos : 1 ≤ m) :
    Within b (growMode a m) (applyLayer x (write d a f)) := by
  intro t i
  by_cases h : i=d
  case neg =>
    simp only [applyLayer,write,h,↓reduceIte]
    exact (hx t i).weaken (by cases a <;> dsimp [growMode] <;> omega)
  subst i
  constructor
  · simp only [applyLayer,write,ite_true]
    exact (addB (hx t d) (ffB (hx t) d a f s room) (by omega)).peak
  rw [writeSim _ _ _ _ e,ite_eq_left rfl]
  obtain ⟨u,v,w⟩ := s
  rw [vd]
  have a1 := (hx t f.i).size
  have a2 := (hx t f.j).size
  have h1 : f.a/2 = -1 ∨ f.a/2 = 0 ∨ f.a/2 = 1 := by omega
  have h2 : f.b/2 = -1 ∨ f.b/2 = 0 ∨ f.b/2 = 1 := by omega
  have mag : (f.a/2 * val (x t f.i) + f.b/2 * val (x t f.j) + f.c/2).natAbs ≤ 2*m+1 := by
    rcases h1 with h|h|h <;> rcases h2 with g|g|g <;> rw [h,g] <;> omega
  cases a <;> simp only [Mode.act,growMode,bit,rel] <;> first | omega | (split <;> omega)
theorem signedRow (hx : Within b m x) (room : 8*m+8 ≤ b) (positive : 1 ≤ m) (k : Fin n) :
    Within b m (flag x k) ∧ (∀ t, Bound b 1 (flag x k t none)) := by
  have e : EvenForm (row (some k) 2) := by simp [EvenForm,row]
  have s : Small (row (some k) 2) := by simp [Small,row]
  have p := writeB hx none .clip _ s e room
  have pos : m > 0 := positive
  have h : Within b m (flag x k) := p pos
  refine ⟨h,fun t => ⟨(h t _).peak,?_⟩⟩
  rw [signal]; unfold bit; split <;> decide
theorem tourB (hx : Within b m x) (room : 8*m+8 ≤ b) (q : E) (hq : Bound b 1 q)
    (u : ∀ t, Bound b 1 (x t none)) (v : Fin n) (s : Nat) :
    let y := tournament x q (key n) (row (some v) 2) s
    Bound b 5 y.1 ∧ Bound b m y.2 := by
  induction s with
  | zero =>
    exact ⟨litB (by decide) (by omega),litB (by simp) (by omega)⟩
  | succ s ih =>
    have f : Bound b 5 ((key n).dot (x s)) := by
      have a := mulB (wtB (w:=4) (m:=2) (by decide) (by omega)) (u s) (by omega)
      have c := mulB (wtB (w:=0) (m:=0) (by decide) (by omega)) (u s) (by omega)
      exact (addB (addB a c (by omega)) (wtB (w:=-2) (m:=1) (by decide) (by omega)) (by omega)).weaken (by omega)
    have r := (mulB hq f (by omega)).weaken (l:=5) (by decide)
    have p : Bound b m ((row (some v) 2).dot (x s)) := by
      refine ⟨(rowB (f:=row (some v) 2) (hx s) (by simp [row]) (by simp [row]) (by simp [row]) room).peak,?_⟩
      change (dotV _ _).natAbs ≤ _
      rw [vrow]; exact (hx s _).size
    exact ⟨winB r.peak ih.1.peak r ih.1,winB r.peak ih.1.peak p ih.2⟩
theorem costOne (hx : Within b m x) (room : 8*m+8 ≤ b) (pos : 1 ≤ m) (i : Instr n) :
    Within b (grow m i) ((emit i).foldl applyLayer x) := by
  cases i with
  | set d a f =>
    have lo : Small (lower f) := by
      have t (w : Sign) : (2*w.z).natAbs ≤ 2 := by cases w <;> decide
      exact ⟨t _,t _,t _⟩
    have e := writeB hx (some d) a _ lo (lowerEven f) room pos
    cases a <;> exact e
  | select_last_where d k v =>
    obtain ⟨h,p⟩ := signedRow hx room pos k
    let y := flag x k
    intro t j
    have q : Bound b 1 ((query n).dot (y t)) := by
      refine ⟨(rowB (f:=query n) (h t) (by simp [query]) (by simp [query]) (by simp [query]) room).peak,?_⟩
      rw [qOne]; decide
    have e := (tourB h room _ q p v t).2
    change Bound b (2*m) (applyLayer y (.head (some d) (query n) (key n) (row (some v) 2)) t j)
    simp only [applyLayer]
    split
    · exact (addB (h t j) (mulB (wtB (w:=2) (m:=1) (by decide) (by omega)) e (by omega))
        (by omega)).weaken (by omega)
    exact (h t j).weaken (by omega)
theorem grows (i : Instr n) (m : Nat) : m ≤ grow m i := by
  cases i with
  | set d a f => cases a <;> simp [grow] <;> omega
  | select_last_where => simp [grow]; omega
theorem growsAll (p : CoreRASP n) (m : Nat) : m ≤ p.foldl grow m := by
  induction p generalizing m with
  | nil => exact Nat.le_refl _
  | cons i p ih => exact Nat.le_trans (grows i m) (ih _)
theorem cost (p : CoreRASP n) (hx : Within b m x) (pos : 1 ≤ m) (room : budget p m ≤ b) :
    Within b (p.foldl grow m) ((compile p).foldl applyLayer x) := by
  induction p generalizing x m with
  | nil => exact hx
  | cons i p ih =>
    have w := grows i m
    have r := growsAll p (grow m i)
    change budget p (grow m i) ≤ b at room
    have q := room
    unfold budget at q
    simp only [compile,List.flatMap_cons,List.foldl_append]
    exact ih (costOne hx (by omega) pos i) (by omega) room
theorem auto (p : CoreRASP n) (pos : 1 ≤ m) (y : Input n) (h : magnitude m y)
    (t : Nat) (j : Wire n) : (circuit (compile p) y t j).peak ≤ budget p m := by
  have room : m ≤ budget p m := by unfold budget; have := growsAll p m; omega
  have u : Within (budget p m) m (load y) := by
    intro t i
    cases i with
    | none => exact litB (by simp) room
    | some a => exact litB (h t a) room
  exact (cost p u pos (Nat.le_refl _) t j).peak
theorem safeEval (p : CoreRASP n) (pos : 1 ≤ m) (y : Input n) (h : magnitude m y)
    (r : Int → Int) (g : Fixes r (budget p m)) : run r (compile p) y = eval p y := by
  rw [← sound]
  funext t i
  exact stable r _ g _ (auto p pos y h t (some i))
end VerifiedRASP

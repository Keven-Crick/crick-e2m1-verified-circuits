module
public import VerifiedCoprocessor.Syndrome
@[expose] public section
namespace VerifiedCoprocessor
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def lane (a : Bank) (b : Bool) : Bank := fun i => a (port b i)

theorem lane_step (b c : Bool) (a : Bank) (u : Instr) :
    lane (step a (liftI b u)) c = if b=c then step (lane a c) u else lane a c := by
  funext i
  by_cases e : b=c
  · subst b
    have h : port c i = port c u.d ↔ i=u.d := by unfold port; omega
    simp [lane,step,liftI,h]
  have h : port c i ≠ port b u.d := by cases b <;> cases c <;> simp [port] at * <;> omega
  simp [lane,step,liftI,e,h]

theorem dual_eval (a : Bank) (p : CoreRASP) (b : Bool) :
    lane (eval (dual p) a) b = eval p (lane a b) := by
  induction p generalizing a with
  | nil => rfl
  | cons u p ih =>
    change lane (eval (dual p) (step (step a (liftI false u)) (liftI true u))) b =
      eval p (step (lane a b) u)
    rw [ih,lane_step,lane_step]
    cases b <;> simp

theorem read_lane (x z : Seq) (p : CoreRASP) (t : Nat) (b : Bool) (m : Option Format) :
    output (dual p) m x z t b = fun i => eval p (mono (if b then z else x)) i t := by
  have h : lane (streams x z) b = mono (if b then z else x) := by
    funext i
    cases b <;> cases i <;> simp [lane,streams,mono,port] <;> apply ite_eq_right <;> omega
  funext i
  rw [output,fixed_run _ _ _ (arith_ok m)]
  change (bv (lane (eval (dual p) (streams x z)) b i t) == 1) = _
  rw [dual_eval,h]
  cases eval p (mono (if b then z else x)) i t <;> rfl

theorem collected (x : Seq) (t : Nat) :
    sevenAt (fun j => eval collect7 (mono x) j t) 2 = block x t := by
  have shift (i : Nat) : last (fun _ => true) (lag x i) = lag x (i+1) := lag_step x i
  simp [collect7,eval,step,fn,mono,sevenAt,block,lag_zero x,shift]

theorem steane_exact (x z : Seq) (t : Nat) (b : Bool) (m : Option Format) :
    let v := output steane m x z t b
    let y := block (if b then z else x) t
    syndrome v = check y ∧ sevenAt v 21 = locate (check y) ∧
      sevenAt v 28 = add7 y (locate (check y)) := by
  dsimp only [steane]
  rw [read_lane,← collected]
  generalize (if b then z else x) = u
  simp only [append_eval]
  generalize eval collect7 (mono u) = a
  simp [eval,rows,decoder,repair,step,fn,syndrome,check,locate,sevenAt,add7]
theorem measured_exact (x z : Seq) (t : Nat) (b : Bool) (m : Option Format) :
    let v := output measured m x z t b
    let s := triple (if b then z else x) t
    syndrome v = s ∧ sevenAt v 21 = locate s := by
  dsimp only [measured]
  rw [read_lane]
  generalize (if b then z else x) = u
  have e : triple u t = let y := block u t; (y.a,y.b,y.c) := rfl
  rw [e,← collected]
  simp only [append_eval]
  generalize eval collect7 (mono u) = a
  simp [eval,decoder,step,fn,syndrome,locate,sevenAt]
end VerifiedCoprocessor

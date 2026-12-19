module
public import VerifiedCoprocessor.Model
@[expose] public section
namespace VerifiedCoprocessor
set_option maxHeartbeats 1500000
theorem stable (r : Int → Int) (h : Fixes r 2) (x : E) (s : Safe x) :
    x.ev r = x.ev id := by
  induction x with
  | lit v => exact h _ s
  | wt w => exact h _ s.2
  | add x y ih jh | mul x y ih jh =>
    rw [E.ev,ih s.1,jh s.2.1]; exact h _ s.2.2
  | relu x ih => rw [E.ev,ih s.1]; exact h _ s.2
  | win a b x y ah bh ih jh =>
    rw [E.ev,ah s.1,bh s.2.1,ih s.2.2.1,jh s.2.2.2]; rfl

structure Rep (x : Bus) (a : Bank) (c : Seq) : Prop where
  safe : ∀ t i, Safe (x t i)
  val : ∀ t i, (x t (i+1)).ev id = bv (a i t)
  aux : ∀ t, (x t 0).ev id = bv (c t)

def Good (x : E) (v : Int) := Safe x ∧ x.ev id = v
variable {x : Bus} {a : Bank} {c : Seq}

theorem reset (h : Rep x a c) : Rep (applyLayer x (ff 0 [])) a (fun _ => false) := by
  have u (t : Nat) : Good (applyLayer x (ff 0 []) t 0) 0 := by
    simp only [Good,applyLayer,ff,List.map,ite_true,ffSum,tap,Aff.dot,Safe,E.ev,id_eq,h.safe,h.aux]
    cases c t <;> decide
  constructor
  · intro t i; cases i with
    | zero => exact (u t).1
    | succ i => exact h.safe t _
  · exact h.val
  · exact fun t => (u t).2

theorem readback (h : Rep x a c) (d : Nat) :
    Rep (applyLayer x (ff (d+1) [tap 0])) (fun j => if j=d then c else a j) c := by
  have u (t : Nat) : Good (applyLayer x (ff (d+1) [tap 0]) t (d+1)) (bv (c t)) := by
    simp only [Good,applyLayer,ff,List.map,ite_true,ffSum,tap,Aff.dot,Safe,E.ev,id_eq,h.safe,h.aux,h.val]
    cases c t <;> cases a d t <;> decide
  constructor
  · intro t i; by_cases e : i=d+1
    · subst i; exact (u t).1
    simpa only [applyLayer,ff,ite_eq_right_iff,e,ite_false] using h.safe t i
  · intro t i; by_cases e : i=d
    · subst i; simpa using (u t).2
    simp [e,applyLayer,ff,h.val]
  · intro t; simp [applyLayer,ff,h.aux]

def Q : Aff := ⟨0,0,0,0,2⟩
def key (i : Nat) : Aff := ⟨4,i+1,0,0,-2⟩
theorem selection (h : Rep x a (fun _ => false)) (i j : Nat) (q : E) (hq : Good q 1) (t : Nat) :
    let w := tournament x q (key i) (tap (j+1)) t
    (Good w.1 0 ∨ Good w.1 1) ∧ Good w.2 (bv (last (a i) (a j) t)) := by
  induction t with
  | zero => exact ⟨.inl (by simp [Good,tournament,Safe,E.ev]),by simp [Good,tournament,Safe,E.ev,last,bv]⟩
  | succ t ih =>
    let w := tournament x q (key i) (tap (j+1)) t
    have s : Good (.mul q ((key i).dot (x t))) (if a i t then 1 else -1) := by
      simp only [Good,key,Aff.dot,Safe,E.ev,id_eq,h.safe,h.val,h.aux,hq.1,hq.2]
      cases a i t <;> decide
    have v : Good ((tap (j+1)).dot (x t)) (bv (a j t)) := by
      simp only [Good,tap,Aff.dot,Safe,E.ev,id_eq,h.safe,h.val,h.aux]
      cases a j t <;> decide
    obtain ⟨b,u⟩ := ih
    change Good w.1 0 ∨ Good w.1 1 at b
    change Good w.2 _ at u
    let z := E.mul q ((key i).dot (x t))
    change Good z _ at s
    change (Good (.win z w.1 z w.1) 0 ∨ Good (.win z w.1 z w.1) 1) ∧
      Good (.win z w.1 ((tap (j+1)).dot (x t)) w.2) _
    rcases b with b|b <;> cases e : a i t <;>
      simp only [Good,Safe,E.ev] <;>
      simp [s.1,s.2,v.1,v.2,b.1,b.2,u.1,u.2,e,last,z] at *

theorem attend (h : Rep x a (fun _ => false)) (i j : Nat) :
    Rep (applyLayer x (.head 0 Q (key i) (tap (j+1)))) a (last (a i) (a j)) := by
  have u (t : Nat) : Good (applyLayer x (.head 0 Q (key i) (tap (j+1))) t 0)
      (bv (last (a i) (a j) t)) := by
    have q : Good (Q.dot (x t)) 1 := by
      simp only [Good,Q,Aff.dot,Safe,E.ev,id_eq,h.safe,h.aux]
      decide
    have g := (selection h i j _ q t).2
    simp only [Good,applyLayer,ite_true,Safe,E.ev,id_eq,h.safe,h.aux,g.1,g.2]
    cases last (a i) (a j) t <;> decide
  constructor
  · intro t j; cases j with
    | zero => exact (u t).1
    | succ j => exact h.safe t _
  · exact h.val
  · exact fun t => (u t).2

theorem local_write (h : Rep x a c) (d i j : Nat) (op : Op) (ne : op ≠ .prev) (t : Nat) :
    Good ((emit ⟨op,d,i,j⟩).foldl applyLayer x t (d+1)) (bv (fn op (a i) (a j) t)) := by
  cases op
  all_goals first | contradiction | skip
  all_goals
    simp only [emit,List.foldl,applyLayer,ff,List.map,ite_true,Good,ffSum,tap,Aff.dot,Safe,E.ev,
      id_eq,h.safe,h.val,h.aux,fn]
    cases a d t <;> cases a i t <;> cases a j t <;> cases c t <;> decide

theorem emit_rep (h : Rep x a c) (u : Instr) : ∃ b, Rep ((emit u).foldl applyLayer x) (step a u) b := by
  obtain ⟨op,d,i,j⟩ := u
  by_cases g : op = .prev
  · subst op
    exact ⟨_,readback (attend (reset h) i j) d⟩
  have pass (t k : Nat) (e : k ≠ d+1) :
      (emit ⟨op,d,i,j⟩).foldl applyLayer x t k = x t k := by
    cases op <;> first | contradiction | simp [emit,applyLayer,ff,e]
  refine ⟨c,?_,?_,?_⟩
  · intro t k; by_cases e : k=d+1
    · subst k; exact (local_write h d i j op g t).1
    rw [pass t k e]; exact h.safe _ _
  · intro t k; by_cases e : k=d
    · subst k; simpa only [step,ite_true] using (local_write h d i j op g t).2
    rw [pass t _ (by omega),h.val]; simp [step,e]
  · intro t; rw [pass t _ (by omega),h.aux]

theorem program_rep (p : CoreRASP) (h : Rep x a c) :
    ∃ b, Rep ((compile p).foldl applyLayer x) (eval p a) b := by
  induction p generalizing a c x with
  | nil => exact ⟨_,h⟩
  | cons u p ih =>
    obtain ⟨b,v⟩ := emit_rep h u
    simpa only [compile,List.flatMap_cons,List.foldl_append,eval,List.foldl] using ih v

theorem compiled (p : CoreRASP) (a : Bank) : ∃ b, Rep (circuit (compile p) a) (eval p a) b := by
  apply program_rep (c:=fun _ => false)
  refine ⟨?_,fun _ _ => rfl,fun _ => rfl⟩
  intro t i
  cases i with
  | zero => simp [load,Safe]
  | succ i => simp only [load,Safe]; cases a i t <;> decide

theorem compile_sound (p : CoreRASP) (a : Bank) (j t : Nat) :
    run id (compile p) a j t = bv (eval p a j t) :=
  (compiled p a).choose_spec.val t j

theorem compile_safe (p : CoreRASP) (a : Bank) (t i : Nat) :
    Safe (circuit (compile p) a t i) := (compiled p a).choose_spec.safe _ _

theorem backtrace (ls : E2M1Transformer) (h : ∀ t i, Safe (ls.foldl applyLayer x t i)) :
    ∀ t i, Safe (x t i) := by
  induction ls generalizing x with
  | nil => exact h
  | cons l ls ih =>
    intro t i
    have g := ih (x:=applyLayer x l) h t i
    cases l <;> simp only [applyLayer] at g <;> split at g
    all_goals first | exact g | exact g.1

theorem every_layer_safe (p : CoreRASP) (a : Bank) (ls rs : E2M1Transformer)
    (h : compile p = ls ++ rs) (t i : Nat) : Safe (circuit ls a t i) := by
  apply backtrace rs
  intro u j
  have g := compile_safe p a u j
  rwa [h,circuit,List.foldl_append] at g

theorem fixed_run (p : CoreRASP) (a : Bank) (r : Int → Int) (h : Fixes r 2) (j t : Nat) :
    run r (compile p) a j t = bv (eval p a j t) :=
  (stable r h _ (compile_safe p a t (j+1))).trans (compile_sound p a j t)

theorem compile_wf (p : CoreRASP) (w : Int) (h : w ∈ codes (compile p)) :
    w ∈ ([-2,0,2,4] : List Int) ∧ E2M1 w ∧ w%2=0 := by
  obtain ⟨l,hl,hw⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨o,d,i,j⟩,_,e⟩ := List.mem_flatMap.mp hl
  have u : w ∈ ([-2,0,2,4] : List Int) := by
    cases o <;> simp [emit] at e
    all_goals (first | subst l | (rcases e with rfl|rfl|rfl)) <;>
      simp [Layer.codes,Aff.codes,tap,ff] at hw ⊢ <;> omega
  refine ⟨u,?_⟩
  simp at u
  rcases u with rfl|rfl|rfl|rfl <;> unfold E2M1 <;> decide
end VerifiedCoprocessor

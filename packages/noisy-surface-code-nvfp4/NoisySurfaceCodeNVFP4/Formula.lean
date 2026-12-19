module
public import NoisySurfaceCodeNVFP4.Precision
@[expose] public section
namespace NoisySurfaceCodeNVFP4

inductive Formula where
  | zero | var (i : Nat) | inv (x : Formula) | join (xor : Bool) (x y : Formula)
def gen (b d : Nat) : Formula → CoreRASP
  | .zero => [⟨.xor,d,0,0⟩]
  | .var i => if i < b then [⟨.inv,d,i,0⟩,⟨.inv,d,d,0⟩] else [⟨.xor,d,0,0⟩]
  | .inv x => gen b d x ++ [⟨.inv,d,d,0⟩]
  | .join f x y => gen b d x ++ gen b (d+1) y ++ [⟨if f then .xor else .both,d,d,d+1⟩]
def block (b : Nat) : Nat → List Formula → CoreRASP
  | _, [] => []
  | d, u::us => gen b d u ++ block b (d+1) us
def delay (p : Nat) : CoreRASP :=
  ⟨.one,p,0,0⟩ :: (List.range p).map (fun i => ⟨.prev,i,p,i⟩)

def val (b : Nat) (x : Seq) : Formula → Bool
  | .zero => false
  | .var i => if i < b then x i else false
  | .inv f => !val b x f
  | .join f u v => if f then val b x u ^^ val b x v else val b x u && val b x v
def Holds (a : Bank) (t : Nat) (x : Seq) (b : Nat) := ∀ i, i < b → a i t = x i
def Keep (a a' : Bank) (d : Nat) := ∀ i, i < d → a' i = a i
theorem append (p q : CoreRASP) (a : Bank) : eval (p++q) a = eval q (eval p a) :=
  List.foldl_append
theorem gen_ok (u : Formula) (b d t : Nat) (a : Bank) (x : Seq)
    (h : Holds a t x b) (hb : b ≤ d) :
    Keep a (eval (gen b d u) a) d ∧ eval (gen b d u) a d t = val b x u := by
  induction u generalizing d a with
  | zero =>
    constructor
    · intro i hi; simp [gen,eval,step,show i ≠ d by omega]
    · simp [gen,eval,step,fn,val]
  | var i =>
    by_cases e : i < b
    · constructor
      · intro j hj; simp [gen,e,eval,step,show j ≠ d by omega]
      · simp [gen,e,eval,step,fn,val,h i e]
    · constructor
      · intro j hj; simp [gen,e,eval,step,show j ≠ d by omega]
      · simp [gen,e,eval,step,fn,val]
  | inv u ih =>
    rw [gen,append]
    obtain ⟨k,q⟩ := ih d a h hb
    constructor
    · intro j hj; change step _ _ j = _
      simp only [step,show j ≠ d by omega,ite_false]; exact k j hj
    · change step _ _ d t = _
      simp [step,fn,q,val]
  | join f u v iu iv =>
    rw [gen,append,append]
    let a' := eval (gen b d u) a
    obtain ⟨k,q⟩ := iu d a h hb
    have e : Holds a' t x b := by
      intro i hi
      rw [show a' i = a i from k i (by omega),h i hi]
    obtain ⟨l,r⟩ := iv (d+1) a' e (by omega)
    have z := (congrFun (l d (by omega)) t).trans q
    constructor
    · intro j hj; change step _ _ j = _
      simp only [step,show j ≠ d by omega, ite_false]
      exact (l j (by omega)).trans (k j hj)
    · change step _ _ d t = _
      change step (eval (gen b (d+1) v) a') _ d t = _
      cases f <;> simp [step,fn,val,z,r]

theorem block_ok (us : List Formula) (b d t : Nat) (a : Bank) (x : Seq)
    (h : Holds a t x b) (hb : b ≤ d) :
    Keep a (eval (block b d us) a) d ∧
    ∀ i, i < us.length → eval (block b d us) a (d+i) t = val b x (us[i]?.getD .zero) := by
  induction us generalizing a d with
  | nil =>
    exact ⟨fun _ _ => rfl,by simp⟩
  | cons u us ih =>
    rw [block,append]
    obtain ⟨k,q⟩ := gen_ok u b d t a x h hb
    obtain ⟨l,r⟩ := ih (d+1) (eval (gen b d u) a)
      (fun i hi => (congrFun (k i (by omega)) t).trans (h i hi)) (by omega)
    refine ⟨fun j hj => (l j (by omega)).trans (k j hj),?_⟩
    intro i hi
    cases i with
    | zero => exact (congrFun (l d (by omega)) t).trans q
    | succ i =>
      simp only [List.length_cons] at hi
      rw [show d+i.succ=d+1+i by omega]
      exact r i (by omega)

theorem delay_ok (p t : Nat) (a : Bank) :
    Holds (eval (delay p) a) (t+1) (fun i => a i t) p := by
  let a' := step a ⟨.one,p,0,0⟩
  have aux (n : Nat) (hn : n ≤ p) :
      let c := eval ((List.range n).map (fun i => ⟨.prev,i,p,i⟩)) a'
      c p = (fun _ => true) ∧ ∀ j, j < p →
        c j = if j < n then last (fun _ => true) (a j) else a j := by
    induction n with
    | zero =>
      exact ⟨by simp [eval,a',step,fn],fun j hj => by simp [eval,a',step,show j ≠ p by omega]⟩
    | succ n ih =>
      obtain ⟨k,e⟩ := ih (by omega)
      simp only [List.range_succ,List.map_append,append,List.map_cons,List.map_nil]
      constructor
      · change step _ _ p = _
        simp [step,show p ≠ n by omega,k]
      intro j hj
      change step _ _ j = _
      by_cases aij : j=n
      · subst j; simp [step,fn,k,e n hj]
      simp [step,aij,e j hj,show j < n+1 ↔ j < n by omega]
  intro i hi
  have q := (aux p (by omega)).2 i hi
  simp only [hi,ite_true] at q
  exact (congrFun q (t+1)).trans (by simp [last])
end NoisySurfaceCodeNVFP4

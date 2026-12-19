module
public import VerifiedCoprocessor.Precision
@[expose] public section
namespace VerifiedCoprocessor
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
def yes : Seq := fun _ => true
def dir (w : Nat → Token) : Seq := fun t => (w t).1
def typ (w : Nat → Token) : Seq := fun t => (w t).2
def prevO (w : Nat → Token) := last yes (dir w)
def prevT (w : Nat → Token) := last yes (typ w)
def flag (w : Nat → Token) := last (fun t => !(dir w t ^^ prevO w t)) (dir w)
def base (w : Nat → Token) := last (fun t => dir w t && !(prevO w t || flag w t)) (typ w)
def violation (p q f b o k : Bool) :=
  (!o && (!(p || f) || (k ^^ ((!p && b) ^^ (p && q))))) || (o && (p && f))
def bad (w : Nat → Token) := last (fun t =>
    violation (prevO w t) (prevT w t) (flag w t) (base w t) (dir w t) (typ w t)) yes
def decodeStack (p q f b e : Bool) : Stack :=
  if e then .fail else if p then (if f then .two b q else .one q) else (if f then .one b else .empty)
theorem decodeStep : ∀ p q f b e o k : Bool, (p = true → f = false → b = q) →
    decodeStack o k (if !(o ^^ p) then o else f) (if o && !(p || f) then k else b)
      (if violation p q f b o k then true else e) = pushPop (decodeStack p q f b e) (o,k) := by decide

theorem bottom (w : Nat → Token) (t : Nat) :
    prevO w t = true → flag w t = false → base w t = prevT w t := by
  cases t with
  | zero => intro h; contradiction
  | succ t =>
    change dir w t = true → (if !(dir w t ^^ prevO w t) then dir w t else flag w t) = false →
      (if dir w t && !(prevO w t || flag w t) then typ w t else base w t) = typ w t
    intro h
    cases e : prevO w t <;> cases g : flag w t <;> simp [h]

theorem parser_invariant (w : Nat → Token) (t : Nat) :
    decodeStack (prevO w t) (prevT w t) (flag w t) (base w t) (bad w t) = parse w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [parse,← ih]
    exact decodeStep (prevO w t) (prevT w t) (flag w t) (base w t) (bad w t) (dir w t) (typ w t) (bottom w t)

theorem dyck_eval (w : Nat → Token) (t : Nat) :
    eval dyck2 (brackets w) 26 t = (!(prevO w t || flag w t) && !bad w t) := by
  simp [eval,dyck2,List.foldl,step,fn,brackets,prevO,prevT,base,bad,flag,violation,dir,typ]
  rfl

theorem dyck_correct (w : Nat → Token) (L : Nat) (r : Int → Int) (h : Fixes r 2) :
    run r (compile dyck2) (brackets w) 26 L = 1 ↔ parse w L = .empty := by
  rw [fixed_run _ _ _ h,dyck_eval,← parser_invariant]
  cases prevO w L <;> cases flag w L <;> cases bad w L <;> simp [bv,decodeStack]
theorem dyck_exact (w : Nat → Token) (L : Nat) (f : Format) :
    run (rnd f) (compile dyck2) (brackets w) 26 L = 1 ↔ parse w L = .empty :=
  dyck_correct w L _ (fixes_two f)

-- A word either fails or shifts height by its balance. Two executions
-- at equal height can keep a difference only in a slot never overwritten.
def height : Stack → Int
  | .one _ => 1 | .two _ _ => 2 | _ => 0
def slot : Stack → Bool → Bool
  | .one b,false => b | .two b _,false => b | .two _ b,true => b | _,_ => false
def drift (w : List Token) := (w.map fun t => if t.1 then (1:Int) else -1).sum
theorem fail_word (w : List Token) : w.foldl pushPop .fail = .fail := by
  induction w with
  | nil => rfl
  | cons u w ih => exact ih

theorem shift_word (w : List Token) (s : Stack) (h : w.foldl pushPop s ≠ .fail) :
    s ≠ .fail ∧ height (w.foldl pushPop s) = height s + drift w := by
  induction w generalizing s with
  | nil => exact ⟨h,by simp [drift]⟩
  | cons u w ih =>
    obtain ⟨a,b⟩ := ih (pushPop s u) h
    have l : s ≠ .fail ∧ height (pushPop s u) = height s + (if u.1 then 1 else -1) := by
      obtain ⟨o,q⟩ := u
      cases s <;> cases o <;> simp [pushPop,height] at a ⊢ <;> grind
    refine ⟨l.1,?_⟩
    rw [List.foldl_cons,b,l.2]; simp [drift,Int.add_assoc]

theorem survives (w : List Token) (s t : Stack) (hs : w.foldl pushPop s ≠ .fail)
    (ht : w.foldl pushPop t ≠ .fail) (e : height s = height t) (i : Bool)
    (d : slot (w.foldl pushPop s) i ≠ slot (w.foldl pushPop t) i) :
    slot (w.foldl pushPop t) i = slot t i ∧ slot (w.foldl pushPop s) i = slot s i := by
  induction w generalizing s t with
  | nil => exact ⟨rfl,rfl⟩
  | cons u w ih =>
    obtain ⟨a,b⟩ := shift_word w (pushPop s u) hs
    obtain ⟨c,f⟩ := shift_word w (pushPop t u) ht
    have g := (shift_word (u::w) s hs).2
    have j := (shift_word (u::w) t ht).2
    simp only [List.foldl_cons] at g j ⊢ d
    obtain ⟨r,l⟩ := ih (pushPop s u) (pushPop t u) hs ht (by omega) d
    rw [r,l] at d ⊢
    obtain ⟨o,q⟩ := u
    clear b f g j hs ht r l
    cases s <;> cases t <;> cases o <;> cases i <;>
      simp [height,pushPop,slot] at e a c d ⊢ <;> grind

theorem stationary (w : List Token) (s : Stack) (d : drift w = 0)
    (h : w.foldl pushPop (w.foldl pushPop s) ≠ .fail) :
    w.foldl pushPop (w.foldl pushPop s) = w.foldl pushPop s := by
  obtain ⟨v,e⟩ := shift_word w (w.foldl pushPop s) h
  have l := (shift_word w s v).2
  have g (i : Bool) : slot (w.foldl pushPop (w.foldl pushPop s)) i = slot (w.foldl pushPop s) i := by
    apply Classical.byContradiction
    intro b
    exact b (survives w s _ v h (by omega) i (Ne.symm b)).1
  have p := g true
  have q := g false
  rw [d,Int.add_zero] at e
  generalize w.foldl pushPop (w.foldl pushPop s) = b at p q h e ⊢
  generalize w.foldl pushPop s = a at p q v e ⊢
  cases a <;> cases b <;> simp [height,slot] at * <;> grind

theorem aperiodic (w : List Token) (s : Stack) :
    let F := fun u => w.foldl pushPop u
    F (F (F (F s))) = F (F (F s)) := by
  let F := fun u => w.foldl pushPop u
  change F (F (F (F s))) = F (F (F s))
  by_cases h : F (F (F s)) = .fail
  · rw [h]; exact fail_word w
  obtain ⟨v,e⟩ := shift_word w (F (F s)) h
  obtain ⟨b,g⟩ := shift_word w (F s) v
  have a := (shift_word w s b).2
  have bounds (t : Stack) : 0 ≤ height t ∧ height t ≤ 2 := by cases t <;> simp [height]
  have j := bounds s
  have k := bounds (F (F (F s)))
  change height (F (F (F s))) = _ at e
  change height (F (F s)) = _ at g
  change height (F s) = _ at a
  have eq : F (F s) = F s := stationary w s (by omega) v
  exact congrArg (fun x => F (F x)) eq
end VerifiedCoprocessor

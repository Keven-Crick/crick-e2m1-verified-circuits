module
public import VerifiedRASP.Exact
@[expose] public section
namespace VerifiedRASP
variable {n : Nat}
def Aligned : E → Prop
  | .lit _ => True | .wt w => w%2 = 0
  | .add a b | .mul a b => Aligned a ∧ Aligned b
  | .relu a => Aligned a
  | .win a b x y => Aligned a ∧ Aligned b ∧ Aligned x ∧ Aligned y
theorem concord (e : E) (h : Aligned e) : e.exactDy = whole (e.ev id) := by
  induction e with
  | lit => rfl
  | wt w => exact ite_eq_left h
  | add a b ah bh | mul a b ah bh =>
    rw [Aligned] at h
    simp [E.exactDy,ah h.1,bh h.2,Dy.add,Dy.mul,whole,E.ev]
  | relu a ah => rw [E.exactDy,ah h]; rfl
  | win a b x y ah bh xh yh =>
    rw [Aligned] at h
    simp [E.exactDy,ah h.1,bh h.2.1,xh h.2.2.1,yh h.2.2.2,whole,E.ev]
    split <;> rfl
theorem ad (f : Aff n) (x : Wire n → E) (ax : ∀ i, Aligned (x i))
    (wf' : ∀ w ∈ f.codes, Valid w) : Aligned (f.dot x) := by
  exact ⟨⟨⟨(wf' _ (by simp [Aff.codes])).2,ax _⟩,⟨(wf' _ (by simp [Aff.codes])).2,ax _⟩⟩,
    (wf' _ (by simp [Aff.codes])).2⟩
theorem affs (x : Wire n → E) (ax : ∀ i, Aligned (x i)) (us : List (Int × Aff n))
    (h : ∀ w ∈ us.flatMap (fun u => u.1 :: u.2.codes), Valid w) : Aligned (ffSum x us) := by
  induction us with
  | nil => exact True.intro
  | cons u us ih =>
    rcases u with ⟨w,f⟩
    refine ⟨⟨(h w (by simp)).2,ad f x ax (fun _ e => h _ (by simp [e]))⟩,
      ih (fun _ e => h _ (by simp [e]))⟩
theorem atop (x : Bus n) (ax : ∀ t i, Aligned (x t i)) (l : Layer n)
    (h : ∀ w ∈ l.codes, Valid w) (t : Nat) (i : Wire n) : Aligned (applyLayer x l t i) := by
  cases l with
  | ff d us =>
    simp only [applyLayer]
    split
    · exact ⟨ax _ _,affs _ (ax t) us h⟩
    exact ax _ _
  | head d q k v =>
    simp only [applyLayer]
    split
    case isFalse => exact ax _ _
    have aq := ad q _ (ax t) (fun _ e => h _ (by simp [Layer.codes,e]))
    have atn (s : Nat) : Aligned (tournament x (q.dot (x t)) k v s).1 ∧
        Aligned (tournament x (q.dot (x t)) k v s).2 := by
      induction s with
      | zero => exact ⟨True.intro,True.intro⟩
      | succ s ih =>
        have a : Aligned (.mul (q.dot (x t)) (k.dot (x s))) :=
          ⟨aq,ad k _ (ax s) (fun _ e => h _ (by simp [Layer.codes,e]))⟩
        have b := ad v _ (ax s) (fun _ e => h _ (by simp [Layer.codes,e]))
        exact ⟨⟨a,ih.1,a,ih.1⟩,⟨a,ih.1,b,ih.2⟩⟩
    exact ⟨ax _ _,⟨rfl,(atn t).2⟩⟩
theorem coherent (p : CoreRASP n) (x : Input n) (t : Nat) (j : Wire n) :
    (circuit (compile p) x t j).exactDy = whole ((circuit (compile p) x t j).ev id) := by
  apply concord
  suffices ∀ (l : List (Layer n)) (b : Bus n), (∀ w ∈ codes l, Valid w) →
      (∀ s i, Aligned (b s i)) → ∀ s i, Aligned (l.foldl applyLayer b s i) from
    this (compile p) (load x) (wf p) (fun _ _ => True.intro) t j
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    intro b h g
    exact ih _ (fun w hw => h w (List.mem_append_right _ hw)) (atop b g a
      (fun w hw => h w (List.mem_append_left _ hw)))
end VerifiedRASP

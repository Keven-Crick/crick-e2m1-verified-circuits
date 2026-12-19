module
public import SurfaceCodeNVFP4.Match
@[expose] public section
namespace SurfaceCodeNVFP4.Shallow

def splice (f : Nat → E) : E → E
  | .lit i => f i.toNat
  | .wt v => .wt v
  | .add a b => .add (splice f a) (splice f b)
  | .mul a b => .mul (splice f a) (splice f b)
  | .relu a => .relu (splice f a)
  | .win a b c d => .win (splice f a) (splice f b) (splice f c) (splice f d)

def index : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2*index bs
def unpack : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,i => (i%2==1) :: unpack n (i/2)
theorem index_ok (w : List Bool) :
    index w < 2^w.length ∧ unpack w.length (index w) = w := by
  induction w with
  | nil => exact ⟨by decide,rfl⟩
  | cons b w ih =>
    simp only [index,List.length_cons,unpack,Nat.pow_succ]
    constructor
    · cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
    · have u : ((if b then 1 else 0) + 2*index w)/2 = index w := by
        split <;> omega
      rw [u,ih.2]
      cases b <;> simp [Nat.add_mod]

def parityStage (c : Code) (i : Nat) := read (rails c i)
def detectorStage (c : Code) (k : Nat) :=
  detector (fun i => .lit i) (unpack c.rows.length k)
def outputStage (c : Code) (i : Nat) := project c i (fun w => .lit (index w))

theorem linkEq (f : Nat → E) (a b : E) (u v : Bool) :
    splice f (eq2 a b u v) = eq2 (splice f a) (splice f b) u v := by
  cases u <;> cases v <;> rfl
theorem linkDet (c : Code) (k : Nat) :
    splice (parityStage c) (detectorStage c k) =
      detector (parityStage c) (unpack c.rows.length k) := by
  simp only [detectorStage,detector,matches4,matches2,both,splice,linkEq,Int.toNat_natCast]

theorem linkReduce (n : Nat) (y : Nat → E) (f g : List Bool → E)
    (h : ∀ w : List Bool, w.length=n → splice y (f w) = g w) :
    splice y (reduceWords n f) = reduceWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [reduceWords,splice]
    congr 1 <;> apply ih <;> intro w hw <;> apply h <;> simp [hw]

def assembled (c : Code) (i : Nat) :=
  splice (fun k => splice (parityStage c) (detectorStage c k)) (outputStage c i)

theorem staged_exact (c : Code) (i : Nat) :
    assembled c i = compileShallowQEC c i := by
  unfold assembled outputStage compileShallowQEC project
  rw [splice]
  congr 1
  apply linkReduce
  intro w hw
  by_cases b : field c i w
  · simp only [b,↓reduceIte,splice,Int.toNat_natCast,linkDet,← hw,(index_ok w).2]
    rfl
  · simp [b,splice]
end SurfaceCodeNVFP4.Shallow

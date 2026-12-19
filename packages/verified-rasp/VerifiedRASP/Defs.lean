module
public import Init
@[expose] public section
namespace VerifiedRASP
variable {n : Nat}
abbrev Sig (α : Type) := Nat → α
abbrev Input (n : Nat) := Sig (Fin n → Int)
def rel (x : Int) := max x 0
def bit (x : Int) : Int := if x > 0 then 1 else 0
inductive Mode where | linear | relu | clip
inductive Sign where | neg | off | pos
def Sign.z : Sign → Int | .neg => -1 | .off => 0 | .pos => 1
structure Form (n : Nat) where
  a : Sign
  i : Fin n
  b : Sign
  j : Fin n
  bias : Sign
def Form.atRow (f : Form n) (x : Fin n → Int) := f.a.z * x f.i + f.b.z * x f.j + f.bias.z
def Mode.act (m : Mode) (x : Int) := match m with
  | .linear => x | .relu => rel x | .clip => bit x
inductive Instr (n : Nat) where
  | set (d : Fin n) (m : Mode) (f : Form n)
  | select_last_where (d key value : Fin n)
abbrev CoreRASP (n : Nat) := List (Instr n)
def last (x : Input n) (k v : Fin n) : Nat → Int
  | 0 => 0
  | t+1 => if x t k > 0 then x t v else last x k v t
def step (x : Input n) (p : Instr n) : Input n := fun t i => match p with
  | .set d m f => if i = d then m.act (f.atRow (x t)) else x t i
  | .select_last_where d k v => if i = d then x t i + last x k v t else x t i
def eval (p : CoreRASP n) (x : Input n) := p.foldl step x
def E2M1 (w : Int) := w.natAbs ∈ [0,1,2,3,4,6,8,12]
abbrev Wire (n : Nat) := Option (Fin n)
structure Aff (n : Nat) where
  a : Int
  i : Wire n
  b : Int
  j : Wire n
  c : Int
def Aff.codes (f : Aff n) := [f.a,f.b,f.c]
inductive Layer (n : Nat) where
  | ff (d : Wire n) (units : List (Int × Aff n))
  | head (d : Wire n) (q k v : Aff n)
abbrev E2M1Transformer (n : Nat) := List (Layer n)
def Layer.codes : Layer n → List Int
  | .ff _ us => us.flatMap fun u => u.1 :: u.2.codes
  | .head _ q k v => q.codes ++ k.codes ++ v.codes ++ [2]
def codes (p : E2M1Transformer n) := p.flatMap Layer.codes
def row (d : Wire n) (a : Int) : Aff n := ⟨a,d,0,none,0⟩
def change (f : Aff n) : Aff n := ⟨-f.a,f.i,-f.b,f.j,-f.c⟩
def eraseUnits (d : Wire n) := [((-2:Int),row d 2),(2,row d (-2))]
def write (d : Wire n) (m : Mode) (f : Aff n) : Layer n :=
  .ff d (eraseUnits d ++ (2,f) :: match m with
    | .linear => [(-2,change f)] | .relu => [] | .clip => [(-2,{f with c := f.c - 2})])
def lower (f : Form n) : Aff n := ⟨2*f.a.z,f.i,2*f.b.z,f.j,2*f.bias.z⟩
def emit : Instr n → E2M1Transformer n
  | .set d m f => [write (some d) m (lower f)]
  | .select_last_where d k v =>
    [write none .clip (row (some k) 2),
     .head (some d) ⟨0,none,0,none,2⟩ ⟨4,none,0,none,-2⟩ (row (some v) 2)]
def compile (p : CoreRASP n) : E2M1Transformer n := p.flatMap emit
inductive E where
  | lit (x : Int) | wt (code : Int) | add (x y : E) | mul (x y : E) | relu (x : E)
  | win (a b x y : E)
def E.ev (r : Int → Int) : E → Int
  | .lit x => r x | .wt w => r (w/2)
  | .add x y => r (x.ev r + y.ev r) | .mul x y => r (x.ev r * y.ev r)
  | .relu x => r (rel (x.ev r))
  | .win a b x y => if a.ev r ≥ b.ev r then x.ev r else y.ev r
def E.subPeak : E → Nat
  | .lit _ | .wt _ => 0
  | .relu x => max (x.ev id).natAbs x.subPeak
  | .add x y | .mul x y => max (max (x.ev id).natAbs x.subPeak) (max (y.ev id).natAbs y.subPeak)
  | .win a b x y => max (max (max (a.ev id).natAbs a.subPeak) (max (b.ev id).natAbs b.subPeak))
      (max (max (x.ev id).natAbs x.subPeak) (max (y.ev id).natAbs y.subPeak))
def E.peak (x : E) := max (x.ev id).natAbs x.subPeak
abbrev Bus (n : Nat) := Sig (Wire n → E)
def Aff.dot (f : Aff n) (x : Wire n → E) : E :=
  .add (.add (.mul (.wt f.a) (x f.i)) (.mul (.wt f.b) (x f.j))) (.wt f.c)
def ffSum (x : Wire n → E) : List (Int × Aff n) → E
  | [] => .lit 0
  | (w,f)::us => .add (.mul (.wt w) (.relu (f.dot x))) (ffSum x us)
def tournament (x : Bus n) (q : E) (k v : Aff n) : Nat → E × E
  | 0 => (.lit 0,.lit 0)
  | t+1 => let old := tournament x q k v t
           let s := E.mul q (k.dot (x t))
           (.win s old.1 s old.1, .win s old.1 (v.dot (x t)) old.2)
def applyLayer (x : Bus n) (l : Layer n) : Bus n := fun t i => match l with
  | .ff d us => if i = d then .add (x t i) (ffSum (x t) us) else x t i
  | .head d q k v => if i = d then .add (x t i) (.mul (.wt 2) (tournament x (q.dot (x t)) k v t).2) else x t i
def load (x : Input n) : Bus n := fun t i => .lit (match i with | none => 0 | some j => x t j)
def circuit (p : E2M1Transformer n) (x : Input n) : Bus n := p.foldl applyLayer (load x)
def run (r : Int → Int) (p : E2M1Transformer n) (x : Input n) : Input n :=
  fun t i => (circuit p x t (some i)).ev r
def TraceBound (b L : Nat) (p : E2M1Transformer n) (x : Input n) :=
  ∀ t, t < L → ∀ j, (circuit p x t j).peak ≤ b
def Fixes (r : Int → Int) (b : Nat) := ∀ x : Int, x.natAbs ≤ b → r x = x
structure Dy where
  num : Int
  pow : Nat
def whole (x : Int) : Dy := ⟨x,0⟩
def unpack (w : Int) : Dy := if w%2=0 then whole (w/2) else ⟨w,1⟩
def Dy.add (a b : Dy) : Dy := ⟨a.num*2^b.pow + b.num*2^a.pow,a.pow+b.pow⟩
def Dy.mul (a b : Dy) : Dy := ⟨a.num*b.num,a.pow+b.pow⟩
def E.exactDy : E → Dy
  | .lit x => whole x | .wt w => unpack w
  | .add x y => x.exactDy.add y.exactDy | .mul x y => x.exactDy.mul y.exactDy
  | .relu x => ⟨rel x.exactDy.num,x.exactDy.pow⟩
  | .win a b x y => if a.exactDy.num*2^b.exactDy.pow ≥ b.exactDy.num*2^a.exactDy.pow then x.exactDy else y.exactDy
def grow (m : Nat) : Instr n → Nat
  | .set _ .clip _ => m
  | .set _ _ _ => 2*m+1
  | .select_last_where _ _ _ => 2*m
def budget (p : CoreRASP n) (m : Nat) := 8*p.foldl grow m + 8
def magnitude (m : Nat) (x : Input n) := ∀ t i, (x t i).natAbs ≤ m
def Fits (p : Nat) (x : Int) := ∃ (m : Int) (s : Nat), m.natAbs < 2^p ∧ x = m*2^s
def Rounds (p : Nat) (r : Int → Int) := ∀ x, (Int.natAbs x ≤ 2^p) → Fits p x → r x = x
structure Machine (A : Type) where
  encode : Int → A
  plus : A → A → A
  times : A → A → A
  relu : A → A
  wins : A → A → Bool
def E.execute {A : Type} (m : Machine A) : E → A
  | .lit x => m.encode x | .wt w => m.encode (w/2)
  | .add x y => m.plus (x.execute m) (y.execute m)
  | .mul x y => m.times (x.execute m) (y.execute m)
  | .relu x => m.relu (x.execute m)
  | .win a b x y => if m.wins (a.execute m) (b.execute m) then x.execute m else y.execute m
def Machine.exact {A : Type} (m : Machine A) (b : Nat) :=
  ∀ x y : Int, x.natAbs ≤ b → y.natAbs ≤ b →
    ((x+y).natAbs ≤ b → m.plus (m.encode x) (m.encode y) = m.encode (x+y)) ∧
    ((x*y).natAbs ≤ b → m.times (m.encode x) (m.encode y) = m.encode (x*y)) ∧
    m.relu (m.encode x) = m.encode (rel x) ∧ (m.wins (m.encode x) (m.encode y) = true ↔ x ≥ y)
def encode4 (w : Int) := (if w < 0 then 8 else 0) + [0,1,2,3,4,6,8,12].idxOf w.natAbs
def decode4 (v : Nat) : Int :=
  (if v < 8 then 1 else -1) * ([0,1,2,3,4,6,8,12] : List Int)[v%8]!
def pack (u v : Int) := encode4 u + 16*encode4 v
def roundedDiv (a d : Nat) : Nat :=
  let q := a/d
  let t := 2*(a%d)
  (if d < t ∨ (d = t ∧ q%2 = 1) then q+1 else q)*d
def nearestMag (f a : Nat) := roundedDiv a (2^(a.log2 - f))
def nearest (f : Nat) (x : Int) : Int :=
  let a := (↑(nearestMag f x.natAbs) : Int)
  if x < 0 then -a else a
abbrev Bits := Sig Bool
def bval (b : Bool) : Int := if b then 1 else 0
def pairIn (a b : Bits) : Input 8 := fun t j => if j=0 then bval (a t) else if j=1 then bval (b t) else 0
def diff : CoreRASP 8 :=
  [.set 2 .clip ⟨.pos,0,.neg,1,.off⟩, .set 3 .clip ⟨.pos,1,.neg,0,.off⟩,
   .set 4 .clip ⟨.pos,2,.pos,3,.off⟩, .set 5 .clip ⟨.neg,4,.off,4,.pos⟩]
def arithmetic (sub : Bool) : CoreRASP 8 := diff ++
  [.select_last_where 6 (if sub then 4 else 5) 1, .set 2 .clip ⟨.pos,4,.neg,6,.off⟩,
   .set 3 .clip ⟨.pos,6,.neg,4,.off⟩, .set 7 .clip ⟨.pos,2,.pos,3,.off⟩]
def compareBits : CoreRASP 8 := diff ++
  [.select_last_where 6 4 1, .select_last_where 7 4 4, .set 7 .clip ⟨.neg,7,.off,7,.pos⟩]
def number (x : Sig Int) : Nat → Int
  | 0 => 0 | t+1 => number x t + 2^t*x t
def unsigned (a : Bits) := number (fun i => bval (a i))
def digits (x : Input 8) := number (fun t => x t 7)
def BinaryOut (x : Input 8) := ∀ t, (x t 7 = 0 ∨ x t 7 = 1) ∧ (x t 6 = 0 ∨ x t 6 = 1)
def ternary (a : Sig (Fin 3)) : Input 5 := fun t j => if j.val < 2 ∧ j.val < (a t).val then 1 else 0
def runningMax : CoreRASP 5 :=
  [.select_last_where 2 0 0, .select_last_where 3 1 1,
   .set 2 .clip ⟨.pos,0,.pos,2,.off⟩, .set 3 .clip ⟨.pos,1,.pos,3,.off⟩, .set 4 .linear ⟨.pos,2,.pos,3,.off⟩]
def maximum (a : Sig (Fin 3)) : Nat → Nat
  | 0 => 0 | t+1 => max (maximum a t) (a t).val
def port (a b : Bits) : Bus 1 := fun t i => .lit (bval (match i with | none => a t | some _ => b t))
def boost : Layer 1 := .head (some 0) ⟨4,none,-4,some 0,-2⟩ ⟨0,none,0,none,2⟩ ⟨0,none,0,none,4⟩
def readLT : Layer 1 := .head none ⟨0,none,0,none,2⟩ ⟨4,some 0,-4,none,-2⟩ ⟨-2,some 0,0,none,4⟩
def tiny (a b : Bits) (L : Nat) := (applyLayer (applyLayer (port a b) boost) readLT L none).ev id
abbrev PairBit := Bool × Bool
def ltTag : PairBit := (false,true)
def gtTag : PairBit := (true,false)
def eqTag : PairBit := (false,false)
def less : List PairBit → Bool
  | [] => false
  | (a,b)::xs => if a=b then less xs else b
section
variable {R : Type} [LE R] [DecidableLE R]
def best {T : Type} (s : T → R) : List T → Option T
  | [] => none
  | x::xs => match best s xs with
    | none => some x | some y => if s y ≤ s x then some x else some y
abbrev Scalar (R : Type) [Add R] [Mul R] := R → R → Option R
variable [Add R] [Mul R]
def summary (xs : List R) : Scalar R := fun a b => best (fun x => a*x+b) xs
def refineRows (F : R → Scalar R → R) : List R → List R
  | [] => []
  | x::xs => F x (summary xs) :: refineRows F xs
def twoScalar (embed : PairBit → R) (F : R → Scalar R → R) (out : Scalar R → Scalar R → Bool)
    (w : List PairBit) := out (summary (w.map embed)) (summary (refineRows F (w.map embed)))
end
def residual (w b o c x : Int) := 4*x + o*rel (w*x+b) + 2*c
def word (a b : Bits) : Nat → List PairBit
  | 0 => []
  | t+1 => (a t,b t)::word a b t
abbrev AffScore (R : Type) [Add R] :=
  {s : PairBit → R // s eqTag + s (true,true) = s ltTag + s gtTag}
def oneView {R : Type} [LE R] [DecidableLE R] [Add R] (w : List PairBit) (s : AffScore R) :=
  best s.val w
def Cancellable (R : Type) [Add R] [Mul R] [OfNat R 0] :=
  (∀ x y b : R, x+b=y+b → x=y) ∧ (∀ x : R, 0*x=0) ∧ (∀ a x y : R, a ≠ 0 → a*x=a*y → x=y)
def StrictSum (R : Type) [Add R] [LE R] :=
  ∀ x y z : R, ¬z ≤ x → ¬z ≤ y → x+y ≠ z+z
end VerifiedRASP
namespace VerifiedRASP
def summaries {R : Type} [LE R] [DecidableLE R] [Mul R] [Add R] :
    List (R → Scalar R → R) → List R → List (Scalar R)
  | [], xs => [summary xs]
  | f::fs, xs => summary xs :: summaries fs (refineRows f xs)
end VerifiedRASP

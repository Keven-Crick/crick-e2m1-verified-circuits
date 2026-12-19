module
public import Init
@[expose] public section
namespace NoisySurfaceCodeNVFP4
abbrev Seq := Nat → Bool
abbrev Bank := Nat → Seq
def bv (b : Bool) : Int := if b then 1 else 0
def last (k v : Seq) : Seq
  | 0 => false
  | t+1 => if k t then v t else last k v t
inductive Op where | one | inv | both | xor | nor | prev
structure Instr where
  op : Op
  d : Nat
  i : Nat
  j : Nat
abbrev CoreRASP := List Instr
def fn (p : Op) (x y : Seq) : Seq := match p with
  | .one => fun _ => true
  | .inv => fun t => !x t
  | .both => fun t => x t && y t
  | .xor => fun t => x t ^^ y t
  | .nor => fun t => !(x t || y t)
  | .prev => last x y
def step (a : Bank) (u : Instr) : Bank := fun i => if i = u.d then fn u.op (a u.i) (a u.j) else a i
def eval (p : CoreRASP) (a : Bank) := p.foldl step a
def E2M1 (w : Int) := w.natAbs ∈ [0,1,2,3,4,6,8,12]
structure Aff where
  a : Int
  i : Nat
  b : Int
  j : Nat
  c : Int
def Aff.codes (f : Aff) := [f.a,f.b,f.c]
inductive Layer where
  | ff (d : Nat) (units : List (Int × Aff))
  | head (d : Nat) (q k v : Aff)
abbrev E2M1Transformer := List Layer
def Layer.codes : Layer → List Int
  | .ff _ us => us.flatMap fun u => u.1 :: u.2.codes
  | .head _ q k v => q.codes ++ k.codes ++ v.codes ++ [2]
def codes (p : E2M1Transformer) := p.flatMap Layer.codes
def tap (i : Nat) : Aff := ⟨2,i,0,0,0⟩
def ff (d : Nat) (us : List Aff) : Layer := .ff d ((-2,tap d) :: us.map (fun f => (2,f)))
def emit (u : Instr) : List Layer :=
  let d := u.d+1
  let i := u.i+1
  let j := u.j+1
  match u.op with
  | .one => [ff d [⟨0,0,0,0,2⟩]]
  | .inv => [ff d [⟨-2,i,0,0,2⟩]]
  | .both => [ff d [⟨2,i,2,j,-2⟩]]
  | .xor => [ff d [⟨2,i,-2,j,0⟩,⟨2,j,-2,i,0⟩]]
  | .nor => [ff d [⟨-2,i,-2,j,2⟩]]
  | .prev => [ff 0 [], .head 0 ⟨0,0,0,0,2⟩ ⟨2,i,0,0,-2⟩ (tap j), ff d [tap 0]]
def compile (p : CoreRASP) : E2M1Transformer := p.flatMap emit
def rel (x : Int) := max x 0
inductive E where
  | lit (x : Int) | wt (code : Int) | add (x y : E) | mul (x y : E) | relu (x : E)
  | win (a b x y : E)
def E.ev (r : Int → Int) : E → Int
  | .lit x => r x | .wt w => r (w/2)
  | .add x y => r (x.ev r + y.ev r) | .mul x y => r (x.ev r * y.ev r)
  | .relu x => r (rel (x.ev r))
  | .win a b x y => if a.ev r ≥ b.ev r then x.ev r else y.ev r
def Safe : E → Prop
  | .lit v => v.natAbs ≤ 2
  | .wt w => w % 2 = 0 ∧ (w/2).natAbs ≤ 2
  | .add x y => Safe x ∧ Safe y ∧ (x.ev id + y.ev id).natAbs ≤ 2
  | .mul x y => Safe x ∧ Safe y ∧ (x.ev id * y.ev id).natAbs ≤ 2
  | .relu x => Safe x ∧ (rel (x.ev id)).natAbs ≤ 2
  | .win a b x y => Safe a ∧ Safe b ∧ Safe x ∧ Safe y
abbrev Row := Nat → E
abbrev Bus := Nat → Row
def Aff.dot (f : Aff) (x : Row) : E :=
  .add (.add (.mul (.wt f.a) (x f.i)) (.mul (.wt f.b) (x f.j))) (.wt f.c)
def ffSum (x : Row) : List (Int × Aff) → E
  | [] => .lit 0
  | (w,f)::us => .add (.mul (.wt w) (.relu (f.dot x))) (ffSum x us)
def tournament (x : Bus) (q : E) (k v : Aff) : Nat → E × E
  | 0 => (.lit 0,.lit 0)
  | t+1 => let old := tournament x q k v t
           let s := E.mul q (k.dot (x t))
           (.win s old.1 s old.1, .win s old.1 (v.dot (x t)) old.2)
def applyLayer (x : Bus) (l : Layer) : Bus := fun t i => match l with
  | .ff d us => if i = d then .add (x t i) (ffSum (x t) us) else x t i
  | .head d q k v => if i = d then .add (x t i) (.mul (.wt 2) (tournament x (q.dot (x t)) k v t).2) else x t i
def load (a : Bank) : Bus := fun t i => .lit (match i with | 0 => 0 | j+1 => bv (a j t))
def circuit (p : E2M1Transformer) (a : Bank) := p.foldl applyLayer (load a)
def run (r : Int → Int) (p : E2M1Transformer) (a : Bank) (j t : Nat) :=
  (circuit p a t (j+1)).ev r
def Fixes (r : Int → Int) (b : Nat) := ∀ x : Int, x.natAbs ≤ b → r x = x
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
def packAll : List Int → List Nat
  | [] => []
  | [u] => [pack u 0]
  | u::v::l => pack u v :: packAll l
def unpackAll (bs : List Nat) := bs.flatMap fun b => [decode4 (b%16),decode4 (b/16)]
inductive Format where | e2m1 | e4m3 | e5m2 | bf16 | fp16 | fp32
def Format.frac : Format → Nat
  | .e2m1 => 1 | .e4m3 => 3 | .e5m2 => 2 | .bf16 => 7 | .fp16 => 10 | .fp32 => 23
def rnd (f : Format) (x : Int) :=
  match f with
  | .e2m1 => max (-6) (min 6 (nearest 1 x))
  | _ => nearest f.frac x
abbrev Pins := Nat × Nat
inductive Route where
  | ff (d : Nat) (ps : List Pins)
  | head (d : Nat) (q k v : Pins)
def pins (a : Aff) : Pins := (a.i,a.j)
def routing : Layer → Route
  | .ff d us => .ff d (us.map fun u => pins u.2)
  | .head d q k v => .head d (pins q) (pins k) (pins v)
def reconnect (p : Pins) (a b c : Int) : Aff := ⟨a,p.1,b,p.2,c⟩
def unitsFrom : List Pins → List Int → Option (List (Int × Aff) × List Int)
  | [],ws => some ([],ws)
  | p::ps,w::a::b::c::ws => (unitsFrom ps ws).map fun (us,t) => ((w,reconnect p a b c)::us,t)
  | _,_ => none
def restore : List Route → List Int → Option E2M1Transformer
  | [],[] => some []
  | .ff d ps::ls,ws => (unitsFrom ps ws).bind fun (us,t) => (restore ls t).map (List.cons (.ff d us))
  | .head d q k v::ls,a::b::c::e::f::g::h::i::j::2::ws =>
    (restore ls ws).map (List.cons (.head d (reconnect q a b c) (reconnect k e f g) (reconnect v h i j)))
  | _,_ => none
def boot (routes : List Route) (bytes : List Nat) := restore routes (unpackAll bytes)
def rowOf (w : Nat) (f : Aff) := ((List.range w).map fun i =>
  (if i = f.i then f.a else 0) + (if i = f.j then f.b else 0)) ++ [f.c]
def matrixRows (w : Nat) : Layer → List (List Int)
  | .ff _ us => (us.map fun u => rowOf w u.2) ++ [us.map Prod.fst]
  | .head _ q k v => [rowOf w q,rowOf w k,rowOf w v,[2]]
end NoisySurfaceCodeNVFP4

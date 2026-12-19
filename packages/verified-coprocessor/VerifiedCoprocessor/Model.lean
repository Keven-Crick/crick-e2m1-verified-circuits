module
public import Init
@[expose] public section
namespace VerifiedCoprocessor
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
  | .prev => [ff 0 [], .head 0 ⟨0,0,0,0,2⟩ ⟨4,i,0,0,-2⟩ (tap j), ff d [tap 0]]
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
abbrev Token := Bool × Bool
inductive Stack where | empty | one (a : Bool) | two (a b : Bool) | fail
  deriving DecidableEq
def pushPop (s : Stack) (u : Token) : Stack := match s, u with
  | .empty,(true,b) => .one b
  | .one a,(true,b) => .two a b
  | .one a,(false,b) => if a=b then .empty else .fail
  | .two a b,(false,c) => if b=c then .one a else .fail
  | _,_ => .fail
def parse (w : Nat → Token) : Nat → Stack
  | 0 => .empty
  | t+1 => pushPop (parse w t) (w t)
def brackets (w : Nat → Token) : Bank := fun i t =>
  if i=0 then (w t).1 else if i=1 then (w t).2 else false
def dyck2 : CoreRASP :=
  [⟨.one,2,0,0⟩,⟨.prev,3,2,0⟩,⟨.prev,4,2,1⟩,⟨.xor,5,0,3⟩,⟨.inv,6,5,0⟩,⟨.prev,7,6,0⟩,
   ⟨.nor,8,3,7⟩,⟨.both,9,0,8⟩,⟨.prev,10,9,1⟩,⟨.inv,11,3,0⟩,⟨.both,12,11,10⟩,⟨.both,13,3,4⟩,
   ⟨.xor,14,12,13⟩,⟨.xor,15,1,14⟩,⟨.nor,16,8,15⟩,⟨.inv,17,16,0⟩,⟨.inv,18,0,0⟩,⟨.both,19,18,17⟩,
   ⟨.both,20,3,7⟩,⟨.both,21,0,20⟩,⟨.nor,22,19,21⟩,⟨.inv,23,22,0⟩,⟨.prev,24,23,2⟩,
   ⟨.inv,25,24,0⟩,⟨.both,26,8,25⟩]
def arith : Option Format → Int → Int | none => id | some f => rnd f
def lag (x : Seq) (i t : Nat) : Bool := if i < t then x (t-1-i) else false
def parity (l : List Nat) (x : Seq) (t : Nat) := l.foldr (fun i b => lag x i t ^^ b) false
def shifts (n : Nat) : CoreRASP := List.replicate n ⟨.prev,3,1,3⟩
def term (i : Nat) : CoreRASP := [⟨.prev,3,1,0⟩] ++ shifts i ++ [⟨.xor,2,2,3⟩]
def clause (l : List Nat) : CoreRASP := [⟨.one,1,0,0⟩,⟨.xor,2,0,0⟩] ++ l.flatMap term
def mono (x : Seq) : Bank := fun i => if i=0 then x else fun _ => false
structure Seven where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  deriving DecidableEq
abbrev Syn := Bool × Bool × Bool
def add7 (x y : Seven) : Seven :=
  ⟨x.a ^^ y.a,x.b ^^ y.b,x.c ^^ y.c,x.d ^^ y.d,x.e ^^ y.e,x.f ^^ y.f,x.g ^^ y.g⟩
def check (x : Seven) : Syn :=
  (x.a ^^ x.c ^^ x.e ^^ x.g, x.b ^^ x.c ^^ x.f ^^ x.g, x.d ^^ x.e ^^ x.f ^^ x.g)
def locate (s : Syn) : Seven :=
  let (a,b,c) := s
  ⟨a && !b && !c,!a && b && !c,a && b && !c,!a && !b && c,a && !b && c,!a && b && c,a && b && c⟩
def block (x : Seq) (t : Nat) : Seven :=
  ⟨lag x 0 t,lag x 1 t,lag x 2 t,lag x 3 t,lag x 4 t,lag x 5 t,lag x 6 t⟩
def collect7 : CoreRASP :=
  [⟨.one,1,0,0⟩,⟨.prev,2,1,0⟩,⟨.prev,3,1,2⟩,⟨.prev,4,1,3⟩,⟨.prev,5,1,4⟩,
   ⟨.prev,6,1,5⟩,⟨.prev,7,1,6⟩,⟨.prev,8,1,7⟩]
def rows : CoreRASP :=
  [⟨.xor,9,2,4⟩,⟨.xor,10,9,6⟩,⟨.xor,11,10,8⟩,⟨.xor,9,3,4⟩,⟨.xor,10,9,7⟩,
   ⟨.xor,12,10,8⟩,⟨.xor,9,5,6⟩,⟨.xor,10,9,7⟩,⟨.xor,13,10,8⟩]
def decoder : CoreRASP :=
  [⟨.inv,14,11,0⟩,⟨.inv,15,12,0⟩,⟨.inv,16,13,0⟩,⟨.both,17,14,15⟩,⟨.both,18,11,15⟩,
   ⟨.both,19,14,12⟩,⟨.both,20,11,12⟩,⟨.both,21,18,16⟩,⟨.both,22,19,16⟩,⟨.both,23,20,16⟩,
   ⟨.both,24,17,13⟩,⟨.both,25,18,13⟩,⟨.both,26,19,13⟩,⟨.both,27,20,13⟩]
def repair : CoreRASP :=
  [⟨.xor,28,2,21⟩,⟨.xor,29,3,22⟩,⟨.xor,30,4,23⟩,⟨.xor,31,5,24⟩,⟨.xor,32,6,25⟩,⟨.xor,33,7,26⟩,⟨.xor,34,8,27⟩]
def port (b : Bool) (i : Nat) := 2*i + b.toNat
def liftI (b : Bool) (u : Instr) : Instr := ⟨u.op,port b u.d,port b u.i,port b u.j⟩
def dual (p : CoreRASP) := p.flatMap (fun u => [liftI false u,liftI true u])
def steane := dual (collect7 ++ rows ++ decoder ++ repair)
def measured := dual (collect7 ++ [⟨.xor,9,0,0⟩,⟨.xor,11,2,9⟩,⟨.xor,12,3,9⟩,⟨.xor,13,4,9⟩] ++ decoder)
def streams (x z : Seq) : Bank := fun i => if i=0 then x else if i=1 then z else fun _ => false
def output (p : CoreRASP) (m : Option Format) (x z : Seq) (t : Nat) (b : Bool) (i : Nat) :=
  run (arith m) (compile p) (streams x z) (port b i) t == 1
def syndrome (v : Nat → Bool) : Syn := (v 11,v 12,v 13)
def sevenAt (v : Nat → Bool) (j : Nat) : Seven := ⟨v j,v (j+1),v (j+2),v (j+3),v (j+4),v (j+5),v (j+6)⟩
def triple (x : Seq) (t : Nat) : Syn := (lag x 0 t,lag x 1 t,lag x 2 t)
def zero7 : Seven := ⟨false,false,false,false,false,false,false⟩
def ones7 : Seven := ⟨true,true,true,true,true,true,true⟩
def g1 : Seven := ⟨true,false,true,false,true,false,true⟩
def g2 : Seven := ⟨false,true,true,false,false,true,true⟩
def g3 : Seven := ⟨false,false,false,true,true,true,true⟩
def dot7 (x y : Seven) := (x.a && y.a) ^^ (x.b && y.b) ^^ (x.c && y.c) ^^ (x.d && y.d) ^^
  (x.e && y.e) ^^ (x.f && y.f) ^^ (x.g && y.g)
def weight (x : Seven) := x.a.toNat+x.b.toNat+x.c.toNat+x.d.toNat+x.e.toNat+x.f.toNat+x.g.toNat
abbrev Frame := Seven × Seven
def Single (p : Frame) := weight (⟨p.1.a || p.2.a,p.1.b || p.2.b,p.1.c || p.2.c,p.1.d || p.2.d,
  p.1.e || p.2.e,p.1.f || p.2.f,p.1.g || p.2.g⟩ : Seven) ≤ 1
def generator (b : Bool) (g : Seven) : Frame := if b then (g,zero7) else (zero7,g)
def symp (p q : Frame) := dot7 p.1 q.2 ^^ dot7 p.2 q.1
abbrev Amp (α : Type) := Option (Bool × Bool × α)
abbrev Wave (α : Type) := Seven → Amp α
def rotate {α : Type} (r s : Bool) (v : Amp α) : Amp α :=
  v.map fun (a,b,x) => (r ^^ a,s ^^ b ^^ (r && a),x)
def action {α : Type} (p : Frame) (ψ : Wave α) : Wave α := fun b =>
  rotate (dot7 p.1 p.2) (dot7 p.2 (add7 p.1 b)) (ψ (add7 p.1 b))
def signed {α : Type} (s : Bool) (ψ : Wave α) : Wave α := fun b => rotate false s (ψ b)
def logical {α : Type} (ψ : Wave α) :=
  ∀ b, ∀ g ∈ [g1,g2,g3], action (generator b g) ψ = ψ
def encode {α : Type} (u v : Amp α) : Wave α := fun b =>
  if check b = (false,false,false) then (if dot7 ones7 b then v else u) else none
def correction (prog : CoreRASP) (m : Option Format) (x z : Seq) (t : Nat) : Frame :=
  (sevenAt (output prog m x z t false) 21,sevenAt (output prog m x z t true) 21)
def send (x : Seven) : Seq
  | 0 => x.g | 1 => x.f | 2 => x.e | 3 => x.d | 4 => x.c | 5 => x.b | 6 => x.a | _ => false
def readings (p : Frame) (b : Bool) : Seq
  | 0 => symp (generator b g3) p | 1 => symp (generator b g2) p
  | 2 => symp (generator b g1) p | _ => false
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
end VerifiedCoprocessor

module
public import NoisySurfaceCodeNVFP4.Formula
@[expose] public section
namespace NoisySurfaceCodeNVFP4
structure Code where
  n : Nat
  rows : List Nat
def surface : Code := ⟨9,[2600,41600,130,133120,325,83200,20,20480]⟩
def steane : Code := ⟨7,[8738,10280,10880,4369,5140,5440]⟩
def patch : Code := ⟨9,[2600,41600,325,83200,20,20610,192554,203857]⟩
def seven : Code := ⟨7,[10280,4369,13878,3495,5440,1020]⟩
def m (c : Code) := 2*c.n
def p (c : Code) := 3*c.rows.length
def sb (c : Code) := 2*c.rows.length
def cb (c : Code) := p c+1
def IE (c : Code) : List Nat :=
  0 :: (List.range c.n).flatMap fun i => [2^(2*i),2^(2*i+1),3*2^(2*i)]
def taps (c : Code) (g : Nat) := (List.range (m c)).filter fun i => g.testBit (i ^^^ 1)
def sym (c : Code) (g e : Nat) := (taps c g).foldr (fun i z => e.testBit i ^^ z) false
def syn (c : Code) (e : Nat) := c.rows.map fun g => sym c g e
inductive Span (c : Code) : Nat → Prop where
  | zero : Span c 0
  | add {g e} : g ∈ c.rows → Span c e → Span c (g ^^^ e)
def Same (c d : Code) := c.n = d.n ∧ c.rows.length = d.rows.length ∧ ∀ e, Span c e ↔ Span d e
inductive Fault where
  | quiet | data (atRound : Fin 3) (e : Nat) | flip (atRound : Fin 3) (bit : Nat)
def legal (c : Code) : Fault → Prop
  | .quiet => True
  | .data _ e => e ∈ IE c ∧ e ≠ 0
  | .flip _ j => j < c.rows.length
def finalE : Fault → Nat
  | .data _ e => e
  | _ => 0
def single (c : Code) (j : Nat) := (List.range c.rows.length).map fun i => i == j
def roundBits (c : Code) (t : Fin 3) : Fault → List Bool
  | .quiet => syn c 0
  | .data r e => syn c (if r ≤ t then e else 0)
  | .flip r j => if t = r then single c j else syn c 0
def history (c d : Code) (u : Fault) := roundBits c 0 u ++ roundBits c 1 u ++ roundBits d 2 u
def Solves (c d : Code) (dec : List Bool → Nat) :=
  ∀ u, legal c u → Span c (finalE u ^^^ dec (history c d u))
def hit (c : Code) (s : List Bool) := (IE c).find? fun u => syn c u == s
def tweak (c : Code) (s : List Bool) := (hit c s).getD 0
def patternF : Nat → List Bool → Formula
  | _, [] => .inv .zero
  | j, b::l => .join false (if b then .var j else .inv (.var j)) (patternF (j+1) l)
def anyF (fs : List Formula) : Formula := .inv (fs.foldr (fun f g => .join false (.inv f) g) (.inv .zero))
def entries (c : Code) := (IE c).map fun e => (syn c e, tweak c (syn c e))
def tweakF (c : Code) (i : Nat) := anyF (((entries c).filter fun z => z.2.testBit i).map fun z => patternF (sb c) z.1)
def body (c : Code) := delay (p c) ++ block (cb c) (cb c) ((List.range (m c)).map (tweakF c))
def compileNoisyQEC (c : Code) := compile (body c)
def ModelInput (c : Code) (a : Bank) (t : Nat) (s : List Bool) :=
  ∀ i, i < p c → a i t = s[i]?.getD false
def Reads (c : Code) (f : Format) (a : Bank) (t v : Nat) :=
  ∀ i, i < m c → run (rnd f) (compileNoisyQEC c) a (cb c+i) (t+1) = bv (v.testBit i)
def Recovers (c d : Code) := ∀ u, legal c u → ∀ f a t, ModelInput d a t (history c d u) →
  ∃ v, Reads d f a t v ∧ v ∈ IE c ∧ Span c (finalE u ^^^ v)
def pad (r : List Int) := r ++ List.replicate ((32-r.length%32)%32) 0
def dense (c : Code) (w : Nat) := ((compileNoisyQEC c).flatMap (matrixRows w)).flatMap pad
def scales (c : Code) (w : Nat) := List.replicate ((dense c w).length / 16) (56 : Nat)

def six : Code := ⟨9,[2600,257794,83013,131774,20935,62291]⟩
def compactOK := ∀ u, legal six u → ∀ f a t, ModelInput six a t (history six six u) →
  ∃ v, Reads six f a t v ∧ v ∈ IE surface ∧ Span surface (finalE u ^^^ v)
def word (c : Code) (e : Nat) :=
  (syn c e).foldr (fun b n => (if b then 1 else 0) + 2*n) (0:Nat)
def LinearRead (F : Nat → Nat) := ∀ i j, F (i ^^^ j) = (F i ^^^ F j)
def CanRead (c : Code) (F : Nat → Nat) := ∃ dec : Nat → Nat, ∀ e ∈ IE c,
  Span c (e ^^^ dec (F (word c e)))
def central (c : Code) := ∀ g ∈ c.rows, ∀ h ∈ c.rows, sym c g h = false
def linearMap : List Nat → Nat → Nat → Nat
  | [],_,_ => 0
  | v::vs,i,x => (if x.testBit i then v else 0) ^^^ linearMap vs (i+1) x
def sketch (vs : List Nat) := linearMap vs 0
def attains (c d : Code) (vs : List Nat) :=
  LinearRead (sketch vs) ∧ (∀ x, sketch vs x < 64) ∧ CanRead c (sketch vs) ∧
  ∀ e ∈ IE c, sketch vs (word c e) = word d e
end NoisySurfaceCodeNVFP4

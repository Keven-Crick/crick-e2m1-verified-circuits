module
public import SurfaceCodeNVFP4.Formula
@[expose] public section
namespace SurfaceCodeNVFP4
structure StabilizerCode where
  n : Nat
  rows : List Nat
  dual : List Nat := []
abbrev Code := StabilizerCode
def m (c : Code) := 2*c.n
def p (c : Code) := m c + c.rows.length
def sb (c : Code) := p c + 1
def cb (c : Code) := sb c + c.rows.length
def IE (c : Code) : List Nat :=
  0 :: (List.range c.n).flatMap fun i => [2^(2*i),2^(2*i+1),3*2^(2*i)]
def taps (c : Code) (g : Nat) := (List.range (m c)).filter fun i => g.testBit (i ^^^ 1)
def sym (c : Code) (g e : Nat) := (taps c g).foldr (fun i z => e.testBit i ^^ z) false
def syn (c : Code) (e : Nat) := c.rows.map fun g => sym c g e
def combo (c : Code) (s : List Bool) (l : List Nat) := l.foldr (fun j a =>
  (if s[j]?.getD false then c.dual[j]?.getD 0 else 0) ^^^ a) 0
def base (c : Code) (s : List Bool) := combo c s (List.range c.rows.length)
def hit (c : Code) (s : List Bool) := (IE c).find? fun u => syn c u == s
def tweak (c : Code) (s : List Bool) := ((hit c s).map fun e => e ^^^ base c s).getD 0
def choose (c : Code) (s : List Bool) := tweak c s ^^^ base c s
def sectionOK (c : Code) := (List.range c.rows.length).all fun i =>
  syn c (c.dual[i]?.getD 0) == (List.range c.rows.length).map (fun j => i == j)
def corr (c : Code) (e : Nat) := choose c (syn c e)
inductive Span (c : Code) : Nat → Prop where
  | zero : Span c 0
  | add {g e} : g ∈ c.rows → Span c e → Span c (g ^^^ e)
def D3 (c : Code) := ∀ e ∈ IE c, ∀ f ∈ IE c, (∀ g ∈ c.rows, sym c g (e ^^^ f) = false) → Span c (e ^^^ f)
def Distinct (c : Code) := ∀ e ∈ IE c, ∀ f ∈ IE c, syn c e = syn c f → e = f
def QValid (c : Code) := ∀ e ∈ IE c, Span c (e ^^^ corr c e)
def source (c : Code) (x : Nat) (s : List Bool) : Seq :=
  fun i => if i < m c then x.testBit i else s[i-m c]?.getD false
def signal (c : Code) (x : Nat) (s : List Bool) : List Bool :=
  (List.range c.rows.length).map fun j => sym c (c.rows[j]?.getD 0) x ^^ s[j]?.getD false
def clauseF (l : List Nat) (j : Nat) :=
  l.foldr (fun i f => Formula.join true (.var i) f) (.var j)
def synFs (c : Code) := (List.range c.rows.length).map fun j =>
  clauseF (taps c (c.rows[j]?.getD 0)) (m c+j)
def patternF : Nat → List Bool → Formula
  | _, [] => .inv .zero
  | j, b::l => .join false (if b then .var j else .inv (.var j)) (patternF (j+1) l)
def anyF (fs : List Formula) : Formula := .inv (fs.foldr (fun f g => .join false (.inv f) g) (.inv .zero))
def entries (c : Code) := (IE c).map fun e => (syn c e, tweak c (syn c e))
def comboF (c : Code) (i : Nat) (l : List Nat) := l.foldr (fun j f =>
  if (c.dual[j]?.getD 0).testBit i then Formula.join true (.var (sb c+j)) f else f) .zero
def tweakF (c : Code) (i : Nat) := anyF (((entries c).filter fun z => z.2.testBit i).map fun z => patternF (sb c) z.1)
def outF (c : Code) (i : Nat) := Formula.join true (tweakF c i) (comboF c i (List.range c.rows.length))
def body (c : Code) : CoreRASP := delay (p c) ++ block (sb c) (sb c) (synFs c) ++
  block (cb c) (cb c) ((List.range (m c)).map (outF c))
abbrev E2M1Network := E2M1Transformer
def compileQEC (c : StabilizerCode) : E2M1Network := compile (body c)
def Input (c : Code) (a : Bank) (t x : Nat) (s : List Bool) := ∀ i, i < p c → a i t = source c x s i
def Reads (c : Code) (f : Format) (a : Bank) (t v : Nat) :=
  ∀ i, i < m c → run (rnd f) (compileQEC c) a (cb c+i) (t+1) = bv (v.testBit i)
def Recovers (c : Code) := ∀ f a t e, e ∈ IE c → Input c a t e [] →
  ∃ v, Reads c f a t v ∧ Span c (e ^^^ v)
end SurfaceCodeNVFP4

import SurfaceCodeNVFP4.Solution
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow
namespace LowerL3

/-- coefficient map: strictly increasing Nat keys, nonzero Int values. Key 0 is the bias input; key j+1 is column j
(any fixed canonical order gives the same sharing decisions as the Python dict keys). -/
abbrev Coef := List (Nat × Int)
/-- coefficient map tagged with the layer its (non-bias) keys index (none: bias-only / empty). -/
structure TC where
  lv : Option Nat
  c : Coef
deriving DecidableEq, Repr

/-- linear merge of two key-sorted maps, summing equal keys and dropping zeros (structural on fuel; the fuel
a.length + b.length always suffices, so the `0` case is unreachable from `plusC`). -/
def mergeF : Nat → Coef → Coef → Coef
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, (k,v)::a, (k',v')::b =>
    if k < k' then (k,v) :: mergeF n a ((k',v')::b)
    else if k' < k then (k',v') :: mergeF n ((k,v)::a) b
    else if v + v' == 0 then mergeF n a b else (k, v+v') :: mergeF n a b
def plusC (a b : Coef) : Coef := mergeF (a.length + b.length) a b
def lvJoin : Option Nat → Option Nat → Option (Option Nat)
  | none, x => some x
  | x, none => some x
  | some a, some b => if a == b then some (some a) else none
def nonBias (c : Coef) : Bool := c.any (·.1 != 0)
def tc (lv : Option Nat) (c : Coef) : TC := ⟨if nonBias c then lv else none, c⟩
def plus (a b : TC) : Option TC := do
  let l ← lvJoin a.lv b.lv
  pure (tc l (plusC a.c b.c))
def neg (a : TC) : TC := ⟨a.lv, a.c.map fun p => (p.1, -p.2)⟩

/-- 8 layers of keys in insertion order (Python `levels`). -/
abbrev St := List (List Coef)
def idxOf (k : Coef) : List Coef → Option Nat
  | [] => none
  | x::xs => if x == k then some 0 else (idxOf k xs).map (·+1)
def setAt (l : Nat) (v : List Coef) : St → St
  | [] => []
  | x::xs => if l == 0 then v :: xs else x :: setAt (l-1) v xs
def layerAt (st : St) (l : Nat) : List Coef := st.getD l []

def go (refs : List TC) : E → Nat → Bool → St → Option (TC × St)
  | .lit i, _, _, st => (refs[i.toNat]?).map fun r => (r, st)
  | .wt w, _, _, st =>
    if w == 0 then some (⟨none, []⟩, st)
    else if w == 2 ∨ w == -2 then some (⟨none, [(0, w/2)]⟩, st) else none
  | .add a b, lv, _, st => do
    let (x, st) ← go refs a lv false st
    let (y, st) ← go refs b lv false st
    let z ← plus x y
    pure (z, st)
  | .mul (.wt w) b, lv, _, st =>
    if w == -2 then (go refs b lv false st).map fun (x, st) => (neg x, st) else none
  | .mul _ _, _, _, _ => none
  | .relu a, lv, final, st => do
    if lv < 1 ∨ 8 < lv then none
    let (x, st) ← go refs a (lv-1) false st
    -- explicit level check: the child's keys must index layer lv-1
    if x.lv.isSome ∧ x.lv ≠ some (lv-1) then none
    if !final ∧ x.c.all (·.2 ≤ 0) then pure (⟨none, []⟩, st)
    else if !final ∧ x.c.all (·.1 == 0) then pure (x, st)
    else do
      if !x.c.all (fun p => p.2 == 1 ∨ p.2 == -1) then none
      let layer := layerAt st (lv-1)
      match (if final then none else idxOf x.c layer) with
      | some k => pure (⟨some lv, [(k+1, 1)]⟩, st)
      | none => pure (⟨some lv, [(layer.length+1, 1)]⟩, setAt (lv-1) (layer ++ [x.c]) st)
  | .win _ _ _ _, _, _, _ => none

def emit (refs : List TC) (lv : Nat) : List E → St → Option (List TC × St)
  | [], st => some ([], st)
  | e::es, st => do
    let (x, st) ← go refs e lv (lv == 8) st
    let (xs, st) ← emit refs lv es st
    pure (x::xs, st)

def stages (c : Code) : List E × List E × List E :=
  let r := c.rows.length
  ((List.range 8).map (parityStage c), (List.range (2^r)).map (detectorStage c), (List.range (m c + r)).map (outputStage c))

def argTC (c : Code) : List TC := (List.range (m c + c.rows.length)).map fun (i : Nat) => ⟨some 0, [(i+1, 1)]⟩
def signTC (c : Code) : List TC := (List.range 8).map fun (j : Nat) => if j < c.rows.length then (⟨some 4, [(j+1,1)]⟩ : TC) else ⟨none, []⟩
def outTC (c : Code) : List TC := (List.range (m c + c.rows.length)).map (fun (i : Nat) => (⟨some 8, [(i+1, 1)]⟩ : TC))
def st0 : St := List.replicate 8 []
/-- parity stage (layers 1-4), or the measured signs as layer-4 inputs on the direct path -/
def front (c : Code) (signs : Bool) : Option (List TC × St) :=
  if signs then some (signTC c, st0) else emit (argTC c) 4 (stages c).1 st0
/-- one dense row from a key-sorted coefficient map, in one linear sweep: columns 0..n-1 (key j+1), then the bias (key 0). -/
def sweep : Nat → Nat → Coef → List Int
  | _, 0, _ => []
  | col, k+1, (j,v)::t => if j == col+1 then v :: sweep (col+1) k t else 0 :: sweep (col+1) k ((j,v)::t)
  | col, k+1, [] => 0 :: sweep (col+1) k []
def rowOf (n : Nat) (key : Coef) : List Int :=
  match key with
  | (0,b)::t => sweep 0 n t ++ [b]
  | t => sweep 0 n t ++ [0]
/-- layer matrices from the final key table (Python: rows from keys, bias column last) -/
def mats (c : Code) (signs : Bool) (st : St) : List (List (List Int)) :=
  let layers := if signs then st.drop 4 else st
  let n0 := if signs then c.rows.length else m c + c.rows.length
  (layers.foldl (fun (acc : Nat × List (List (List Int))) keys =>
      let n := acc.1
      (keys.length, acc.2 ++ [keys.map (rowOf n)])) (n0, [])).2
def finish (c : Code) (signs : Bool) (o : List TC) (st : St) : Option (List (List (List Int))) :=
  if o ≠ outTC c then none
  else if (mats c signs st).any (·.isEmpty) then none
  else some (mats c signs st)
/-- Python `lower`: the layer matrices (rows of coefficients in {-1,0,1}, bias column last). -/
def lowerL (c : Code) (signs : Bool) : Option (List (List (List Int))) := do
  let (h, st4) ← front c signs
  let (z, st7) ← emit h 7 (stages c).2.1 st4
  let (o, st8) ← emit z 8 (stages c).2.2 st7
  finish c signs o st8

theorem emit_nil (refs : List TC) (lv : Nat) (st : St) : emit refs lv [] st = some ([], st) := rfl
theorem emit_cons (refs : List TC) (lv : Nat) (e : E) (es : List E) (st : St) :
    emit refs lv (e::es) st = (go refs e lv (lv == 8) st).bind (fun p =>
      (emit refs lv es p.2).bind (fun q => some (p.1 :: q.1, q.2))) := rfl
theorem emit_append (refs : List TC) (lv : Nat) : ∀ (l1 l2 : List E) (st : St) (x1 x2 : List TC) (s1 s2 : St),
    emit refs lv l1 st = some (x1, s1) → emit refs lv l2 s1 = some (x2, s2) →
    emit refs lv (l1 ++ l2) st = some (x1 ++ x2, s2)
  | [], l2, st, x1, x2, s1, s2, h1, h2 => by
    simp only [emit_nil, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1; simpa using h2
  | e::es, l2, st, x1, x2, s1, s2, h1, h2 => by
    rw [emit_cons] at h1
    rw [List.cons_append, emit_cons]
    cases hg : go refs e lv (lv == 8) st with
    | none => simp [hg] at h1
    | some p =>
      simp only [hg, Option.bind_some] at h1 ⊢
      cases he : emit refs lv es p.2 with
      | none => simp [he] at h1
      | some q =>
        simp only [he, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [emit_append refs lv es l2 p.2 q.1 x2 q.2 s2 he h2]
        rfl
/-- chunked emission: `l.drop a` = its `k`-chunk followed by `l.drop (a+k)` -/
theorem emit_split (refs : List TC) (lv : Nat) (l : List E) (a k : Nat) (st s1 s2 : St) (x1 x2 : List TC)
    (h1 : emit refs lv ((l.drop a).take k) st = some (x1, s1)) (h2 : emit refs lv (l.drop (a+k)) s1 = some (x2, s2)) :
    emit refs lv (l.drop a) st = some (x1 ++ x2, s2) := by
  have e : l.drop a = (l.drop a).take k ++ l.drop (a+k) := by
    rw [← List.drop_drop]; exact (List.take_append_drop k (l.drop a)).symm
  rw [e]; exact emit_append refs lv _ _ st x1 x2 s1 s2 h1 h2
theorem emit_end (refs : List TC) (lv : Nat) (l : List E) (a : Nat) (st : St) (h : l.length ≤ a) :
    emit refs lv (l.drop a) st = some ([], st) := by rw [List.drop_eq_nil_of_le h]; rfl
/-- the composition used for every code and path. -/
theorem lowerL_eq (c : Code) (signs : Bool) (h z o : List TC) (st4 st7 st8 : St) (ms : List (List (List Int)))
    (hf : front c signs = some (h, st4)) (hd : emit h 7 (stages c).2.1 st4 = some (z, st7))
    (ho : emit z 8 (stages c).2.2 st7 = some (o, st8)) (hfin : finish c signs o st8 = some ms) :
    lowerL c signs = some ms := by
  unfold lowerL
  rw [hf]; show (emit h 7 (stages c).2.1 st4).bind _ = _
  rw [hd]; show (emit z 8 (stages c).2.2 st7).bind _ = _
  rw [ho]; exact hfin

/-- extend a key table by appending new keys per layer -/
def extend (st : St) (ds : List (List Coef)) : St := (st.zip ds).map fun p => p.1 ++ p.2

def nib : Int → Nat
  | .ofNat 1 => 2
  | .negSucc 0 => 10
  | _ => 0
/-- nibble stream of one network: each row padded to a multiple of 32 nibbles. -/
def nibbles (mats : List (List (List Int))) : List Nat :=
  mats.flatMap fun a => a.flatMap fun row =>
    let s := ((row.length + 31) / 32) * 32
    row.map nib ++ List.replicate (s - row.length) 0


/-- nibble stream straight from the key table (zeros emitted as Nat literals, no Int detour). -/
def sweepN : Nat → Nat → Coef → List Nat
  | _, 0, _ => []
  | col, k+1, (j,v)::t => if j == col+1 then nib v :: sweepN (col+1) k t else 0 :: sweepN (col+1) k ((j,v)::t)
  | col, k+1, [] => 0 :: sweepN (col+1) k []
def rowN (n : Nat) (key : Coef) : List Nat :=
  let s := ((n + 1 + 31) / 32) * 32
  (match key with
   | (0,b)::t => sweepN 0 n t ++ [nib b]
   | t => sweepN 0 n t ++ [0]) ++ List.replicate (s - (n + 1)) 0
def nibKeys (c : Code) (signs : Bool) (st : St) : List Nat :=
  let layers := if signs then st.drop 4 else st
  let n0 := if signs then c.rows.length else m c + c.rows.length
  (layers.foldl (fun (acc : Nat × List Nat) keys => (keys.length, acc.2 ++ keys.flatMap (rowN acc.1))) (n0, [])).2

def unrow : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x % 16 :: unrow k (x / 16)
/-- decode 128-bit row literals (16 bytes, little-endian, low nibble then high nibble) -/
def decodeRows (ls : List Nat) : List Nat := ls.flatMap (unrow 32)

def lowerNibbles (c : Code) (signs : Bool) : List Nat := ((lowerL c signs).map nibbles).getD []
end LowerL3

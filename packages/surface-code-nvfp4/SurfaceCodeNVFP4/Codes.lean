module
public import SurfaceCodeNVFP4.Recovery
@[expose] public section
namespace SurfaceCodeNVFP4
def surface : Code := ⟨9,[2600,41600,130,133120,325,83200,20,20480],[4,65,1,1028,2,514,10,8192]⟩
def perfect : Code := ⟨5,[105,420,657,582],[4,9,6,1]⟩
def steane : Code := ⟨7,[8738,10280,10880,4369,5140,5440],[1,4,64,2,8,128]⟩
def hamming : Code := ⟨15,[572662306,673720360,713042560,715816960,286331153,336860180,356521280,357908480],[1,4,64,16384,2,8,128,32768]⟩
def wt (c : Code) (x : Nat) := ((List.range c.n).filter fun i => x.testBit (2*i) || x.testBit (2*i+1)).length
def paramsOK (c : Code) (k x z : Nat) : Bool :=
  let central := fun v => c.rows.all fun g => !(sym c g v) && !(sym c v g)
  c.n == c.rows.length + k && (c.rows ++ c.dual ++ [x,z]).all (fun g => decide (g < 2^(m c))) &&
  c.rows.all central && central x && central z && sym c x z && wt c x == 3 && wt c z == 3 &&
  sectionOK c
def pairTest (c : Code) (strict : Bool) :=
  let es := (IE c).map fun e => (e,syn c e)
  es.all fun a => es.all fun b =>
    a.2 != b.2 || a.1 == b.1 || (!strict && c.rows.contains (a.1 ^^^ b.1))
theorem pair_okay (c : Code) (strict : Bool) (h : pairTest c strict = true)
    (e f : Nat) (he : e ∈ IE c) (hf : f ∈ IE c) (eq : syn c e = syn c f) :
    e = f ∨ (strict = false ∧ (e ^^^ f) ∈ c.rows) := by
  have r := List.all_eq_true.mp h (e,syn c e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  have z := List.all_eq_true.mp r (f,syn c f) (List.mem_map.mpr ⟨f,hf,rfl⟩)
  simpa [eq] using z
theorem strict_okay (c : Code) (h : pairTest c true = true) : Distinct c := by
  intro e he f hf eq
  simpa using pair_okay c true h e f he hf eq
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

theorem surface_d3 : D3 surface := by
  have test : pairTest surface false = true := by decide +kernel
  intro e he f hf u
  rcases pair_okay surface false test e f he hf ((residual _ _ _).mpr u) with rfl|⟨_,hm⟩
  · rw [Nat.xor_self]; exact .zero
  simpa using (Span.add hm (Span.zero (c:=surface)))
theorem perfect_unique : Distinct perfect := by
  apply strict_okay
  decide +kernel
theorem steane_unique : Distinct steane := by
  apply strict_okay
  decide +kernel
theorem hamming_unique : Distinct hamming := by
  apply strict_okay
  decide +kernel

theorem surface_parameters : paramsOK surface 1 4161 42 = true := by
  decide +kernel
theorem perfect_parameters : paramsOK perfect 1 133 521 = true := by
  decide +kernel
theorem steane_parameters : paramsOK steane 1 21 42 = true := by
  decide +kernel
theorem hamming_parameters : paramsOK hamming 7 21 42 = true := by
  decide +kernel
theorem surface_recovers : Recovers surface := by
  exact compileQEC_recovers_all_d3 _ surface_d3
theorem perfect_recovers : Recovers perfect := by
  exact compileQEC_recovers_all_d3 _ (uniqueD3 _ perfect_unique)
theorem steane_recovers : Recovers steane := by
  exact compileQEC_recovers_all_d3 _ (uniqueD3 _ steane_unique)
theorem hamming_recovers : Recovers hamming := by
  exact compileQEC_recovers_all_d3 _ (uniqueD3 _ hamming_unique)

theorem surface_collision : ¬ Distinct surface := by
  intro h
  have bad := h 4 (by decide) 16 (by decide) (by decide +kernel)
  contradiction

theorem surface_logical (f : Format) (a : Bank) (t e : Nat)
    (he : e ∈ IE surface) (h : Input surface a t e []) :
    ∃ v, Reads surface f a t v ∧ Span surface (e ^^^ v) ∧
      sym surface 4161 (e ^^^ v) = false ∧ sym surface 42 (e ^^^ v) = false := by
  obtain ⟨v,r,s⟩ := surface_recovers f a t e he h
  exact ⟨v,r,s,comm_preserved surface 4161 _ (by decide +kernel) s,
    comm_preserved surface 42 _ (by decide +kernel) s⟩
end SurfaceCodeNVFP4

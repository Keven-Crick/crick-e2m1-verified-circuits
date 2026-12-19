module
import SurfaceCodeNVFP4.Solution
meta import SurfaceCodeNVFP4.Model
meta import SurfaceCodeNVFP4.Spec
meta import SurfaceCodeNVFP4.Codes
meta import SurfaceCodeNVFP4.Shallow
meta import SurfaceCodeNVFP4.Match
meta import SurfaceCodeNVFP4.Staged
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow

def arr (ss : List String) := "[" ++ String.intercalate "," ss ++ "]"
def expr : E → String
  | .lit i => arr ["0",toString i]
  | .wt w => arr ["1",toString w]
  | .add a b => arr ["2",expr a,expr b]
  | .mul a b => arr ["3",expr a,expr b]
  | .relu a => arr ["4",expr a]
  | .win _ _ _ _ => "null"
def stage (n : Nat) (f : Nat → E) := arr ((List.range n).map (fun i => expr (f i)))
def table (name : String) (c : Code) :=
  let r := c.rows.length
  arr ["\"" ++ name ++ "\"", toString (m c),toString r,stage 8 (parityStage c),
    stage (2^r) (detectorStage c),stage (m c+r) (outputStage c)]
public def main : IO Unit := do
  IO.println (arr [table "surface" surface,table "perfect" perfect,
    table "steane" steane,table "hamming" hamming])

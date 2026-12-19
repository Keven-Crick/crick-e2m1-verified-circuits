module
import VerifiedCoprocessor.Solution
meta import VerifiedCoprocessor.Model
meta import VerifiedCoprocessor.Brackets
meta import VerifiedCoprocessor.Syndrome
meta import VerifiedCoprocessor.Steane
open VerifiedCoprocessor

namespace Table
def arr (ss : List String) := "[" ++ String.intercalate "," ss ++ "]"
def tapJSON (f : Aff) : String :=
  arr [toString f.a,toString f.i,toString f.b,toString f.j,toString f.c]
def layerJSON : Layer → String
  | .ff d us => arr ["\"ff\"",toString d,arr (us.map fun (o,f) => arr [toString o,tapJSON f])]
  | .head d q k v => arr ["\"head\"",toString d,tapJSON q,tapJSON k,tapJSON v]
def pinJSON (p : Pins) := arr [toString p.1,toString p.2]
def routeJSON : Route → String
  | .ff d ps => arr ["\"ff\"",toString d,arr (ps.map pinJSON)]
  | .head d q k v => arr ["\"head\"",toString d,pinJSON q,pinJSON k,pinJSON v]
def network (name : String) (p : CoreRASP) : String :=
  let net := compile p
  let w := codes net
  let width := p.foldl (fun n u => max n (max u.d (max u.i u.j) + 2)) 1
  "{\"name\":\"" ++ name ++ "\",\"width\":" ++ toString width ++ ",\"instructions\":" ++
    toString p.length ++ ",\"layers\":" ++ arr (net.map layerJSON) ++
    ",\"routes\":" ++ arr ((net.map routing).map routeJSON) ++
    ",\"packed\":" ++ arr ((packAll w).map toString) ++ "}"
def bundle (lags : List Nat) : String :=
  "{\"schema\":1,\"doubled\":true,\"low_nibble_first\":true,\"lags\":" ++
    arr (lags.map toString) ++ ",\"networks\":" ++ arr [
    network "dyck2" dyck2,network "steane" steane,network "measured" measured,
    network "clause" (clause lags)] ++ "}"
end Table

public def main (args : List String) : IO UInt32 := do
  let some lags := args.mapM String.toNat? | do
    IO.eprintln "Expected nonnegative lag indices."
    return 2
  IO.println (Table.bundle lags)
  return 0

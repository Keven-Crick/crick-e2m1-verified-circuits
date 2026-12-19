module
import NoisySurfaceCodeNVFP4.Solution
meta import NoisySurfaceCodeNVFP4.Model
meta import NoisySurfaceCodeNVFP4.Formula
meta import NoisySurfaceCodeNVFP4.Spec
meta import NoisySurfaceCodeNVFP4.Dense
open NoisySurfaceCodeNVFP4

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
def bundle (cs : List (String × Code)) : String :=
  "{\"schema\":1,\"doubled\":true,\"low_nibble_first\":true,\"lags\":[0],\"networks\":" ++
    arr (cs.map fun (n,c) => network n (body c)) ++ "}"
end Table


def dump (dir : String) (cs : List (String × Code)) : IO Unit := do
  IO.FS.createDirAll dir
  let denseFile ← IO.FS.Handle.mk (dir ++ "/dense.e2m1") .write
  let scalesFile ← IO.FS.Handle.mk (dir ++ "/block.e4m3") .write
  let sparseFile ← IO.FS.Handle.mk (dir ++ "/sparse.e2m1") .write
  for (_,c) in cs do
    let w := (body c).foldl (fun n u => max n (max u.d (max u.i u.j) + 2)) 1
    for layer in compileNoisyQEC c do
      let ds := (matrixRows w layer).flatMap pad
      denseFile.write (ByteArray.mk ((packAll ds).map Nat.toUInt8).toArray)
      scalesFile.write (ByteArray.mk (Array.replicate (ds.length/16) 56))
      sparseFile.write (ByteArray.mk ((packAll layer.codes).map Nat.toUInt8).toArray)
  IO.println (Table.bundle cs)

public def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] =>
    dump dir [("surface",patch),("steane",seven),("surface6",six)]
    return 0
  | _ => return 2

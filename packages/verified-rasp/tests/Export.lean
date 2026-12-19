module
import VerifiedRASP.Solution
meta import VerifiedRASP.Defs

open VerifiedRASP
namespace ExportWeights
variable {n : Nat}
def arr (xs : List String) : String := "[" ++ String.intercalate "," xs ++ "]"
def portId : Wire n → Nat
  | none => n
  | some i => i.val
def tap (f : Aff n) := arr [toString f.a, toString (portId f.i), toString f.b, toString (portId f.j), toString f.c]
def layer : Layer n → String
  | .ff d us => arr ["\"ff\"",toString (portId d),arr (us.map fun u => arr [toString u.1, tap u.2])]
  | .head d q k v => arr ["\"head\"",toString (portId d),tap q,tap k,tap v]
def bytes : List Int → List Nat
  | [] => []
  | [a] => [pack a 0]
  | a::b::xs => pack a b :: bytes xs
def entry (label : String) (net : E2M1Transformer n) := arr ["\"" ++ label ++ "\"", toString (n+1), arr (net.map layer),arr ((bytes (codes net)).map toString)]
def exportAll := arr [
  entry "add" (compile (arithmetic false)),entry "sub" (compile (arithmetic true)),
  entry "cmp" (compile compareBits),entry "max" (compile runningMax),
  entry "tiny" [boost,readLT]]
#eval IO.println exportAll
end ExportWeights

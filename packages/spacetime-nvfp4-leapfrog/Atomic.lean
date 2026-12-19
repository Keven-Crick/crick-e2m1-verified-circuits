-- SPDX-License-Identifier: Apache-2.0
import Proof
namespace SpaceTime
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
def noGate := [(0,0)] ++ ((List.range 24).map fun i => (1 <<< i,0)) ++
  (List.range 3).flatMap fun r =>
    (errors 9).map fun e => (((surface e * 65793 >>> (8*r)) <<< (8*r)),e)
def raw (b : Batch) := (b.1.zip b.2).zipIdx.all fun (((_,e),j),i) =>
  e ^^^ (readOut (direct b).2 i &&& 262143) == gen (j%256) && j < 512
theorem partition : [b0,b1,b10,b19].flatMap Prod.fst = noGate ∧ noGate.length = 106 := by decide +kernel
theorem atomic : [b0,b1,b10,b19].all raw = true := by decide +kernel
#print axioms atomic
#print axioms partition
end SpaceTime

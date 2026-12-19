import SurfaceCodeNVFP4Bytes.W_perfect_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_operfect_direct_12 : LowerL3.emit dall_perfect_direct 8 ((((stages perfect).2.2).drop 12).take 2) os_perfect_direct_6 = some (ox_perfect_direct_12, os_perfect_direct_12) := by decide +kernel

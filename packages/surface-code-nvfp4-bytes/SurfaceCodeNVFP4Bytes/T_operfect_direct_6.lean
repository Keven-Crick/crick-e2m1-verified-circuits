import SurfaceCodeNVFP4Bytes.W_perfect_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_operfect_direct_6 : LowerL3.emit dall_perfect_direct 8 ((((stages perfect).2.2).drop 6).take 6) os_perfect_direct_0 = some (ox_perfect_direct_6, os_perfect_direct_6) := by decide +kernel

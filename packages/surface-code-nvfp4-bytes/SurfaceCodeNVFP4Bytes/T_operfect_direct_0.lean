import SurfaceCodeNVFP4Bytes.W_perfect_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_operfect_direct_0 : LowerL3.emit dall_perfect_direct 8 ((((stages perfect).2.2).drop 0).take 6) ds_perfect_direct_0 = some (ox_perfect_direct_0, os_perfect_direct_0) := by decide +kernel

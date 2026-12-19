import SurfaceCodeNVFP4Bytes.W_perfect_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dperfect_direct_0 : LowerL3.emit (signTC perfect) 7 ((((stages perfect).2.1).drop 0).take 16) st0 = some (dx_perfect_direct_0, ds_perfect_direct_0) := by decide +kernel

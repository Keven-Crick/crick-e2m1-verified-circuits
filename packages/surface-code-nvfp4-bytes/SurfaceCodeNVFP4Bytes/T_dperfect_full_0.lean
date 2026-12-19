import SurfaceCodeNVFP4Bytes.W_perfect_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dperfect_full_0 : LowerL3.emit pall_perfect_full 7 ((((stages perfect).2.1).drop 0).take 16) ps_perfect_full_6 = some (dx_perfect_full_0, ds_perfect_full_0) := by decide +kernel

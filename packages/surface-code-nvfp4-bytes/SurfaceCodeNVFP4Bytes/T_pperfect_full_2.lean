import SurfaceCodeNVFP4Bytes.W_perfect_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_pperfect_full_2 : LowerL3.emit (argTC perfect) 4 ((((stages perfect).1).drop 2).take 2) ps_perfect_full_0 = some (px_perfect_full_2, ps_perfect_full_2) := by decide +kernel

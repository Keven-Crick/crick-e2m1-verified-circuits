import SurfaceCodeNVFP4Bytes.W_perfect_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_pperfect_full_4 : LowerL3.emit (argTC perfect) 4 ((((stages perfect).1).drop 4).take 2) ps_perfect_full_2 = some (px_perfect_full_4, ps_perfect_full_4) := by decide +kernel

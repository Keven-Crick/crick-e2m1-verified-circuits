import SurfaceCodeNVFP4Bytes.W_perfect_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_pperfect_full_6 : LowerL3.emit (argTC perfect) 4 ((((stages perfect).1).drop 6).take 2) ps_perfect_full_4 = some (px_perfect_full_6, ps_perfect_full_6) := by decide +kernel

import SurfaceCodeNVFP4Bytes.W_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_psteane_full_4 : LowerL3.emit (argTC steane) 4 ((((stages steane).1).drop 4).take 2) ps_steane_full_2 = some (px_steane_full_4, ps_steane_full_4) := by decide +kernel

import SurfaceCodeNVFP4Bytes.W_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_psteane_full_6 : LowerL3.emit (argTC steane) 4 ((((stages steane).1).drop 6).take 2) ps_steane_full_4 = some (px_steane_full_6, ps_steane_full_6) := by decide +kernel

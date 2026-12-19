import SurfaceCodeNVFP4Bytes.W_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_psteane_full_0 : LowerL3.emit (argTC steane) 4 ((((stages steane).1).drop 0).take 2) st0 = some (px_steane_full_0, ps_steane_full_0) := by decide +kernel

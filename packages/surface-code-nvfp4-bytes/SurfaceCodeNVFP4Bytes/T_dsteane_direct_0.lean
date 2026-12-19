import SurfaceCodeNVFP4Bytes.W_steane_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dsteane_direct_0 : LowerL3.emit (signTC steane) 7 ((((stages steane).2.1).drop 0).take 64) st0 = some (dx_steane_direct_0, ds_steane_direct_0) := by decide +kernel

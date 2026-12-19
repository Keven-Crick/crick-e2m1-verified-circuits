import SurfaceCodeNVFP4Bytes.W_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dsteane_full_0 : LowerL3.emit pall_steane_full 7 ((((stages steane).2.1).drop 0).take 64) ps_steane_full_6 = some (dx_steane_full_0, ds_steane_full_0) := by decide +kernel

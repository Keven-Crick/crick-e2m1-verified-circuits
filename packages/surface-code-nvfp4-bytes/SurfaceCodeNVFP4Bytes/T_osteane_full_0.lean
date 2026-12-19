import SurfaceCodeNVFP4Bytes.W_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osteane_full_0 : LowerL3.emit dall_steane_full 8 ((((stages steane).2.2).drop 0).take 6) ds_steane_full_0 = some (ox_steane_full_0, os_steane_full_0) := by decide +kernel

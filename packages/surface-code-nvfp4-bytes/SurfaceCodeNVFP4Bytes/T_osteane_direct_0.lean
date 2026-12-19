import SurfaceCodeNVFP4Bytes.W_steane_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osteane_direct_0 : LowerL3.emit dall_steane_direct 8 ((((stages steane).2.2).drop 0).take 6) ds_steane_direct_0 = some (ox_steane_direct_0, os_steane_direct_0) := by decide +kernel

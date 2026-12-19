import SurfaceCodeNVFP4Bytes.W_steane_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osteane_direct_12 : LowerL3.emit dall_steane_direct 8 ((((stages steane).2.2).drop 12).take 6) os_steane_direct_6 = some (ox_steane_direct_12, os_steane_direct_12) := by decide +kernel

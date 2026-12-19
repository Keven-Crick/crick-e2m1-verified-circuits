import SurfaceCodeNVFP4Bytes.W_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osteane_full_18 : LowerL3.emit dall_steane_full 8 ((((stages steane).2.2).drop 18).take 2) os_steane_full_12 = some (ox_steane_full_18, os_steane_full_18) := by decide +kernel

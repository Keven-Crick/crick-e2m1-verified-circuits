import SurfaceCodeNVFP4Bytes.W_surface_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osurface_direct_18 : LowerL3.emit dall_surface_direct 8 ((((stages surface).2.2).drop 18).take 6) os_surface_direct_12 = some (ox_surface_direct_18, os_surface_direct_18) := by decide +kernel

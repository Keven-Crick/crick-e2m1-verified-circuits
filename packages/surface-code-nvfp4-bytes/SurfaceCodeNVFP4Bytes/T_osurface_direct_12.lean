import SurfaceCodeNVFP4Bytes.W_surface_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osurface_direct_12 : LowerL3.emit dall_surface_direct 8 ((((stages surface).2.2).drop 12).take 6) os_surface_direct_6 = some (ox_surface_direct_12, os_surface_direct_12) := by decide +kernel

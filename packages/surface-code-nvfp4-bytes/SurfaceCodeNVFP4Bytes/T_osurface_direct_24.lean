import SurfaceCodeNVFP4Bytes.W_surface_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osurface_direct_24 : LowerL3.emit dall_surface_direct 8 ((((stages surface).2.2).drop 24).take 2) os_surface_direct_18 = some (ox_surface_direct_24, os_surface_direct_24) := by decide +kernel

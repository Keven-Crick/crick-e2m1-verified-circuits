import SurfaceCodeNVFP4Bytes.W_surface_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osurface_direct_0 : LowerL3.emit dall_surface_direct 8 ((((stages surface).2.2).drop 0).take 6) ds_surface_direct_192 = some (ox_surface_direct_0, os_surface_direct_0) := by decide +kernel

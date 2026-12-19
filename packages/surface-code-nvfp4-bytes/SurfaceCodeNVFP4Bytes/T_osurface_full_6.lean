import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_osurface_full_6 : LowerL3.emit dall_surface_full 8 ((((stages surface).2.2).drop 6).take 6) os_surface_full_0 = some (ox_surface_full_6, os_surface_full_6) := by decide +kernel

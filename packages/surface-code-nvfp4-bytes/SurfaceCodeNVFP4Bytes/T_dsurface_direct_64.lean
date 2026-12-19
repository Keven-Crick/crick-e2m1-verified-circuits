import SurfaceCodeNVFP4Bytes.W_surface_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dsurface_direct_64 : LowerL3.emit (signTC surface) 7 ((((stages surface).2.1).drop 64).take 64) ds_surface_direct_0 = some (dx_surface_direct_64, ds_surface_direct_64) := by decide +kernel

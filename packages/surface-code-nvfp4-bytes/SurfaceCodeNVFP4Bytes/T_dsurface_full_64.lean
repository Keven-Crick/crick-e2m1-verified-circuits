import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dsurface_full_64 : LowerL3.emit pall_surface_full 7 ((((stages surface).2.1).drop 64).take 64) ds_surface_full_0 = some (dx_surface_full_64, ds_surface_full_64) := by decide +kernel

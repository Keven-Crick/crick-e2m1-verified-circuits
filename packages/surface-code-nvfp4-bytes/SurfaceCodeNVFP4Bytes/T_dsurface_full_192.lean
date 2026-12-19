import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dsurface_full_192 : LowerL3.emit pall_surface_full 7 ((((stages surface).2.1).drop 192).take 64) ds_surface_full_128 = some (dx_surface_full_192, ds_surface_full_192) := by decide +kernel

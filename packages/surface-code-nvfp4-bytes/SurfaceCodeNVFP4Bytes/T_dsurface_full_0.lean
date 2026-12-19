import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dsurface_full_0 : LowerL3.emit pall_surface_full 7 ((((stages surface).2.1).drop 0).take 64) ps_surface_full_6 = some (dx_surface_full_0, ds_surface_full_0) := by decide +kernel

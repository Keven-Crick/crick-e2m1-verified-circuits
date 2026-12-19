import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_psurface_full_2 : LowerL3.emit (argTC surface) 4 ((((stages surface).1).drop 2).take 2) ps_surface_full_0 = some (px_surface_full_2, ps_surface_full_2) := by decide +kernel

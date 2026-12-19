import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_psurface_full_4 : LowerL3.emit (argTC surface) 4 ((((stages surface).1).drop 4).take 2) ps_surface_full_2 = some (px_surface_full_4, ps_surface_full_4) := by decide +kernel

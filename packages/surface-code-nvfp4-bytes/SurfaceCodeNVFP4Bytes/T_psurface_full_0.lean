import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_psurface_full_0 : LowerL3.emit (argTC surface) 4 ((((stages surface).1).drop 0).take 2) st0 = some (px_surface_full_0, ps_surface_full_0) := by decide +kernel

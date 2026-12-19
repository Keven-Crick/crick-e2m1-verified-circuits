import SurfaceCodeNVFP4Bytes.W_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_surface_full : finish surface false oall_surface_full fin_surface_full = some (mats surface false fin_surface_full) := by decide +kernel

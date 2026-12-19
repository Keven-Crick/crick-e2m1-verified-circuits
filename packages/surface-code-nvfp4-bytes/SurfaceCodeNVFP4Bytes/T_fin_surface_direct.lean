import SurfaceCodeNVFP4Bytes.W_surface_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_surface_direct : finish surface true oall_surface_direct fin_surface_direct = some (mats surface true fin_surface_direct) := by decide +kernel

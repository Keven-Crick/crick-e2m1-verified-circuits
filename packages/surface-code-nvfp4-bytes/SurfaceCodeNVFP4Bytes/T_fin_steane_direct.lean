import SurfaceCodeNVFP4Bytes.W_steane_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_steane_direct : finish steane true oall_steane_direct fin_steane_direct = some (mats steane true fin_steane_direct) := by decide +kernel

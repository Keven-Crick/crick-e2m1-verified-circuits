import SurfaceCodeNVFP4Bytes.W_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_steane_full : finish steane false oall_steane_full fin_steane_full = some (mats steane false fin_steane_full) := by decide +kernel

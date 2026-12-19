import SurfaceCodeNVFP4Bytes.W_perfect_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_perfect_full : finish perfect false oall_perfect_full fin_perfect_full = some (mats perfect false fin_perfect_full) := by decide +kernel

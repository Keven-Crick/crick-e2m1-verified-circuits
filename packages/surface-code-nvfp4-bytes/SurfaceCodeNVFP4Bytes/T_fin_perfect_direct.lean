import SurfaceCodeNVFP4Bytes.W_perfect_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_perfect_direct : finish perfect true oall_perfect_direct fin_perfect_direct = some (mats perfect true fin_perfect_direct) := by decide +kernel

import SurfaceCodeNVFP4Bytes.W_hamming_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_hamming_direct : finish hamming true oall_hamming_direct fin_hamming_direct = some (mats hamming true fin_hamming_direct) := by decide +kernel

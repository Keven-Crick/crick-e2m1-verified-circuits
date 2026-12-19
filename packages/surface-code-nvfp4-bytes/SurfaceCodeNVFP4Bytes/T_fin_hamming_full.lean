import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_fin_hamming_full : finish hamming false oall_hamming_full fin_hamming_full = some (mats hamming false fin_hamming_full) := by decide +kernel

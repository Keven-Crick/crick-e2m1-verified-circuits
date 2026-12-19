import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_ohamming_full_36 : LowerL3.emit dall_hamming_full 8 ((((stages hamming).2.2).drop 36).take 2) os_hamming_full_30 = some (ox_hamming_full_36, os_hamming_full_36) := by decide +kernel

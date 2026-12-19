import SurfaceCodeNVFP4Bytes.W_hamming_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_ohamming_direct_18 : LowerL3.emit dall_hamming_direct 8 ((((stages hamming).2.2).drop 18).take 6) os_hamming_direct_12 = some (ox_hamming_direct_18, os_hamming_direct_18) := by decide +kernel

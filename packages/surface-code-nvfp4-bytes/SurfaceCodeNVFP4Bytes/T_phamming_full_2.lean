import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_phamming_full_2 : LowerL3.emit (argTC hamming) 4 ((((stages hamming).1).drop 2).take 2) ps_hamming_full_0 = some (px_hamming_full_2, ps_hamming_full_2) := by decide +kernel

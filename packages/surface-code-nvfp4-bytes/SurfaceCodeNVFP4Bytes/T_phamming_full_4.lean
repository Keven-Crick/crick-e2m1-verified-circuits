import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_phamming_full_4 : LowerL3.emit (argTC hamming) 4 ((((stages hamming).1).drop 4).take 2) ps_hamming_full_2 = some (px_hamming_full_4, ps_hamming_full_4) := by decide +kernel

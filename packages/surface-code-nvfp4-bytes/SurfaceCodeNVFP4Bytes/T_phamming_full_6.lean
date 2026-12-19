import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_phamming_full_6 : LowerL3.emit (argTC hamming) 4 ((((stages hamming).1).drop 6).take 2) ps_hamming_full_4 = some (px_hamming_full_6, ps_hamming_full_6) := by decide +kernel

import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_phamming_full_0 : LowerL3.emit (argTC hamming) 4 ((((stages hamming).1).drop 0).take 2) st0 = some (px_hamming_full_0, ps_hamming_full_0) := by decide +kernel

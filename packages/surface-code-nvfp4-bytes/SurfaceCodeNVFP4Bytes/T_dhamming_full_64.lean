import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dhamming_full_64 : LowerL3.emit pall_hamming_full 7 ((((stages hamming).2.1).drop 64).take 64) ds_hamming_full_0 = some (dx_hamming_full_64, ds_hamming_full_64) := by decide +kernel

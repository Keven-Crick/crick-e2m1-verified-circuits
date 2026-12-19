import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dhamming_full_128 : LowerL3.emit pall_hamming_full 7 ((((stages hamming).2.1).drop 128).take 64) ds_hamming_full_64 = some (dx_hamming_full_128, ds_hamming_full_128) := by decide +kernel

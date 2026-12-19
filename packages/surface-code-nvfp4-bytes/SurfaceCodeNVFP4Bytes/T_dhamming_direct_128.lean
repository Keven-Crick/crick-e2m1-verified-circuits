import SurfaceCodeNVFP4Bytes.W_hamming_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dhamming_direct_128 : LowerL3.emit (signTC hamming) 7 ((((stages hamming).2.1).drop 128).take 64) ds_hamming_direct_64 = some (dx_hamming_direct_128, ds_hamming_direct_128) := by decide +kernel

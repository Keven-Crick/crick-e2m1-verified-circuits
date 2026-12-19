import SurfaceCodeNVFP4Bytes.W_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_dhamming_full_0 : LowerL3.emit pall_hamming_full 7 ((((stages hamming).2.1).drop 0).take 64) ps_hamming_full_6 = some (dx_hamming_full_0, ds_hamming_full_0) := by decide +kernel

import SurfaceCodeNVFP4Bytes.W_hamming_full
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_hamming_full : nibbles (mats hamming false fin_hamming_full) = decodeRows lit_hamming_full := by decide +kernel

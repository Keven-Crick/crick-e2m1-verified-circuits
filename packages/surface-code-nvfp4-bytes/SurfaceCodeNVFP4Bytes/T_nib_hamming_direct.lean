import SurfaceCodeNVFP4Bytes.W_hamming_direct
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_hamming_direct : nibbles (mats hamming true fin_hamming_direct) = decodeRows lit_hamming_direct := by decide +kernel

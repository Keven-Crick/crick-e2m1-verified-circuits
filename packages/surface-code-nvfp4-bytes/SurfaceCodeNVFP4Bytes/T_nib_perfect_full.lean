import SurfaceCodeNVFP4Bytes.W_perfect_full
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_perfect_full : nibbles (mats perfect false fin_perfect_full) = decodeRows lit_perfect_full := by decide +kernel

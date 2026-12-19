import SurfaceCodeNVFP4Bytes.W_perfect_direct
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_perfect_direct : nibbles (mats perfect true fin_perfect_direct) = decodeRows lit_perfect_direct := by decide +kernel

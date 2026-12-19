import SurfaceCodeNVFP4Bytes.W_steane_direct
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_steane_direct : nibbles (mats steane true fin_steane_direct) = decodeRows lit_steane_direct := by decide +kernel

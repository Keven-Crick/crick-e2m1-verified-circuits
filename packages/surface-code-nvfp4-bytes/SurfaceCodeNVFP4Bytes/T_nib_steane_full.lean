import SurfaceCodeNVFP4Bytes.W_steane_full
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_steane_full : nibbles (mats steane false fin_steane_full) = decodeRows lit_steane_full := by decide +kernel

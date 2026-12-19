import SurfaceCodeNVFP4Bytes.W_surface_full
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_surface_full : nibbles (mats surface false fin_surface_full) = decodeRows lit_surface_full := by decide +kernel

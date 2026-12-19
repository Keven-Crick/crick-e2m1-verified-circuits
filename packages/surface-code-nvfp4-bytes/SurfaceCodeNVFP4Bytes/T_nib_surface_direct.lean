import SurfaceCodeNVFP4Bytes.W_surface_direct
import SurfaceCodeNVFP4Bytes.Lits
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem T_nib_surface_direct : nibbles (mats surface true fin_surface_direct) = decodeRows lit_surface_direct := by decide +kernel

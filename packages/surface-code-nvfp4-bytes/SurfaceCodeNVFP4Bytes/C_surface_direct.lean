import SurfaceCodeNVFP4Bytes.T_dsurface_direct_0
import SurfaceCodeNVFP4Bytes.T_dsurface_direct_64
import SurfaceCodeNVFP4Bytes.T_dsurface_direct_128
import SurfaceCodeNVFP4Bytes.T_dsurface_direct_192
import SurfaceCodeNVFP4Bytes.T_osurface_direct_0
import SurfaceCodeNVFP4Bytes.T_osurface_direct_6
import SurfaceCodeNVFP4Bytes.T_osurface_direct_12
import SurfaceCodeNVFP4Bytes.T_osurface_direct_18
import SurfaceCodeNVFP4Bytes.T_osurface_direct_24
import SurfaceCodeNVFP4Bytes.T_fin_surface_direct
import SurfaceCodeNVFP4Bytes.T_nib_surface_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_dsurface_direct : LowerL3.emit (signTC surface) 7 (((stages surface).2.1).drop 0) st0 = some (dall_surface_direct, ds_surface_direct_192) := (emit_split (signTC surface) 7 ((stages surface).2.1) 0 64 _ _ _ _ _ T_dsurface_direct_0 (emit_split (signTC surface) 7 ((stages surface).2.1) 64 64 _ _ _ _ _ T_dsurface_direct_64 (emit_split (signTC surface) 7 ((stages surface).2.1) 128 64 _ _ _ _ _ T_dsurface_direct_128 (emit_split (signTC surface) 7 ((stages surface).2.1) 192 64 _ _ _ _ _ T_dsurface_direct_192 (emit_end (signTC surface) 7 ((stages surface).2.1) 256 ds_surface_direct_192 (by decide +kernel))))))
theorem H_dsurface_direct : LowerL3.emit (signTC surface) 7 ((stages surface).2.1) st0 = some (dall_surface_direct, ds_surface_direct_192) := by
  have h := C_dsurface_direct
  rwa [List.drop_zero] at h
theorem C_osurface_direct : LowerL3.emit dall_surface_direct 8 (((stages surface).2.2).drop 0) ds_surface_direct_192 = some (oall_surface_direct, os_surface_direct_24) := (emit_split dall_surface_direct 8 ((stages surface).2.2) 0 6 _ _ _ _ _ T_osurface_direct_0 (emit_split dall_surface_direct 8 ((stages surface).2.2) 6 6 _ _ _ _ _ T_osurface_direct_6 (emit_split dall_surface_direct 8 ((stages surface).2.2) 12 6 _ _ _ _ _ T_osurface_direct_12 (emit_split dall_surface_direct 8 ((stages surface).2.2) 18 6 _ _ _ _ _ T_osurface_direct_18 (emit_split dall_surface_direct 8 ((stages surface).2.2) 24 2 _ _ _ _ _ T_osurface_direct_24 (emit_end dall_surface_direct 8 ((stages surface).2.2) 26 os_surface_direct_24 (by decide +kernel)))))))
theorem H_osurface_direct : LowerL3.emit dall_surface_direct 8 ((stages surface).2.2) ds_surface_direct_192 = some (oall_surface_direct, os_surface_direct_24) := by
  have h := C_osurface_direct
  rwa [List.drop_zero] at h
theorem LOWER_surface_direct : lowerNibbles surface true = decodeRows lit_surface_direct := by
  have hf : front surface true = some (signTC surface, st0) := rfl
  have e := lowerL_eq surface true _ _ _ _ _ _ _ hf H_dsurface_direct H_osurface_direct T_fin_surface_direct
  unfold lowerNibbles
  rw [e]
  exact T_nib_surface_direct

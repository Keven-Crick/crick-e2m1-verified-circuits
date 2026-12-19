import SurfaceCodeNVFP4Bytes.T_psurface_full_0
import SurfaceCodeNVFP4Bytes.T_psurface_full_2
import SurfaceCodeNVFP4Bytes.T_psurface_full_4
import SurfaceCodeNVFP4Bytes.T_psurface_full_6
import SurfaceCodeNVFP4Bytes.T_dsurface_full_0
import SurfaceCodeNVFP4Bytes.T_dsurface_full_64
import SurfaceCodeNVFP4Bytes.T_dsurface_full_128
import SurfaceCodeNVFP4Bytes.T_dsurface_full_192
import SurfaceCodeNVFP4Bytes.T_osurface_full_0
import SurfaceCodeNVFP4Bytes.T_osurface_full_6
import SurfaceCodeNVFP4Bytes.T_osurface_full_12
import SurfaceCodeNVFP4Bytes.T_osurface_full_18
import SurfaceCodeNVFP4Bytes.T_osurface_full_24
import SurfaceCodeNVFP4Bytes.T_fin_surface_full
import SurfaceCodeNVFP4Bytes.T_nib_surface_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_psurface_full : LowerL3.emit (argTC surface) 4 (((stages surface).1).drop 0) st0 = some (pall_surface_full, ps_surface_full_6) := (emit_split (argTC surface) 4 ((stages surface).1) 0 2 _ _ _ _ _ T_psurface_full_0 (emit_split (argTC surface) 4 ((stages surface).1) 2 2 _ _ _ _ _ T_psurface_full_2 (emit_split (argTC surface) 4 ((stages surface).1) 4 2 _ _ _ _ _ T_psurface_full_4 (emit_split (argTC surface) 4 ((stages surface).1) 6 2 _ _ _ _ _ T_psurface_full_6 (emit_end (argTC surface) 4 ((stages surface).1) 8 ps_surface_full_6 (by decide +kernel))))))
theorem H_psurface_full : LowerL3.emit (argTC surface) 4 ((stages surface).1) st0 = some (pall_surface_full, ps_surface_full_6) := by
  have h := C_psurface_full
  rwa [List.drop_zero] at h
theorem C_dsurface_full : LowerL3.emit pall_surface_full 7 (((stages surface).2.1).drop 0) ps_surface_full_6 = some (dall_surface_full, ds_surface_full_192) := (emit_split pall_surface_full 7 ((stages surface).2.1) 0 64 _ _ _ _ _ T_dsurface_full_0 (emit_split pall_surface_full 7 ((stages surface).2.1) 64 64 _ _ _ _ _ T_dsurface_full_64 (emit_split pall_surface_full 7 ((stages surface).2.1) 128 64 _ _ _ _ _ T_dsurface_full_128 (emit_split pall_surface_full 7 ((stages surface).2.1) 192 64 _ _ _ _ _ T_dsurface_full_192 (emit_end pall_surface_full 7 ((stages surface).2.1) 256 ds_surface_full_192 (by decide +kernel))))))
theorem H_dsurface_full : LowerL3.emit pall_surface_full 7 ((stages surface).2.1) ps_surface_full_6 = some (dall_surface_full, ds_surface_full_192) := by
  have h := C_dsurface_full
  rwa [List.drop_zero] at h
theorem C_osurface_full : LowerL3.emit dall_surface_full 8 (((stages surface).2.2).drop 0) ds_surface_full_192 = some (oall_surface_full, os_surface_full_24) := (emit_split dall_surface_full 8 ((stages surface).2.2) 0 6 _ _ _ _ _ T_osurface_full_0 (emit_split dall_surface_full 8 ((stages surface).2.2) 6 6 _ _ _ _ _ T_osurface_full_6 (emit_split dall_surface_full 8 ((stages surface).2.2) 12 6 _ _ _ _ _ T_osurface_full_12 (emit_split dall_surface_full 8 ((stages surface).2.2) 18 6 _ _ _ _ _ T_osurface_full_18 (emit_split dall_surface_full 8 ((stages surface).2.2) 24 2 _ _ _ _ _ T_osurface_full_24 (emit_end dall_surface_full 8 ((stages surface).2.2) 26 os_surface_full_24 (by decide +kernel)))))))
theorem H_osurface_full : LowerL3.emit dall_surface_full 8 ((stages surface).2.2) ds_surface_full_192 = some (oall_surface_full, os_surface_full_24) := by
  have h := C_osurface_full
  rwa [List.drop_zero] at h
theorem LOWER_surface_full : lowerNibbles surface false = decodeRows lit_surface_full := by
  have hf := (H_psurface_full : front surface false = some (_, _))
  have e := lowerL_eq surface false _ _ _ _ _ _ _ hf H_dsurface_full H_osurface_full T_fin_surface_full
  unfold lowerNibbles
  rw [e]
  exact T_nib_surface_full

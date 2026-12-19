import SurfaceCodeNVFP4Bytes.T_psteane_full_0
import SurfaceCodeNVFP4Bytes.T_psteane_full_2
import SurfaceCodeNVFP4Bytes.T_psteane_full_4
import SurfaceCodeNVFP4Bytes.T_psteane_full_6
import SurfaceCodeNVFP4Bytes.T_dsteane_full_0
import SurfaceCodeNVFP4Bytes.T_osteane_full_0
import SurfaceCodeNVFP4Bytes.T_osteane_full_6
import SurfaceCodeNVFP4Bytes.T_osteane_full_12
import SurfaceCodeNVFP4Bytes.T_osteane_full_18
import SurfaceCodeNVFP4Bytes.T_fin_steane_full
import SurfaceCodeNVFP4Bytes.T_nib_steane_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_psteane_full : LowerL3.emit (argTC steane) 4 (((stages steane).1).drop 0) st0 = some (pall_steane_full, ps_steane_full_6) := (emit_split (argTC steane) 4 ((stages steane).1) 0 2 _ _ _ _ _ T_psteane_full_0 (emit_split (argTC steane) 4 ((stages steane).1) 2 2 _ _ _ _ _ T_psteane_full_2 (emit_split (argTC steane) 4 ((stages steane).1) 4 2 _ _ _ _ _ T_psteane_full_4 (emit_split (argTC steane) 4 ((stages steane).1) 6 2 _ _ _ _ _ T_psteane_full_6 (emit_end (argTC steane) 4 ((stages steane).1) 8 ps_steane_full_6 (by decide +kernel))))))
theorem H_psteane_full : LowerL3.emit (argTC steane) 4 ((stages steane).1) st0 = some (pall_steane_full, ps_steane_full_6) := by
  have h := C_psteane_full
  rwa [List.drop_zero] at h
theorem C_dsteane_full : LowerL3.emit pall_steane_full 7 (((stages steane).2.1).drop 0) ps_steane_full_6 = some (dall_steane_full, ds_steane_full_0) := (emit_split pall_steane_full 7 ((stages steane).2.1) 0 64 _ _ _ _ _ T_dsteane_full_0 (emit_end pall_steane_full 7 ((stages steane).2.1) 64 ds_steane_full_0 (by decide +kernel)))
theorem H_dsteane_full : LowerL3.emit pall_steane_full 7 ((stages steane).2.1) ps_steane_full_6 = some (dall_steane_full, ds_steane_full_0) := by
  have h := C_dsteane_full
  rwa [List.drop_zero] at h
theorem C_osteane_full : LowerL3.emit dall_steane_full 8 (((stages steane).2.2).drop 0) ds_steane_full_0 = some (oall_steane_full, os_steane_full_18) := (emit_split dall_steane_full 8 ((stages steane).2.2) 0 6 _ _ _ _ _ T_osteane_full_0 (emit_split dall_steane_full 8 ((stages steane).2.2) 6 6 _ _ _ _ _ T_osteane_full_6 (emit_split dall_steane_full 8 ((stages steane).2.2) 12 6 _ _ _ _ _ T_osteane_full_12 (emit_split dall_steane_full 8 ((stages steane).2.2) 18 2 _ _ _ _ _ T_osteane_full_18 (emit_end dall_steane_full 8 ((stages steane).2.2) 20 os_steane_full_18 (by decide +kernel))))))
theorem H_osteane_full : LowerL3.emit dall_steane_full 8 ((stages steane).2.2) ds_steane_full_0 = some (oall_steane_full, os_steane_full_18) := by
  have h := C_osteane_full
  rwa [List.drop_zero] at h
theorem LOWER_steane_full : lowerNibbles steane false = decodeRows lit_steane_full := by
  have hf := (H_psteane_full : front steane false = some (_, _))
  have e := lowerL_eq steane false _ _ _ _ _ _ _ hf H_dsteane_full H_osteane_full T_fin_steane_full
  unfold lowerNibbles
  rw [e]
  exact T_nib_steane_full

import SurfaceCodeNVFP4Bytes.T_dsteane_direct_0
import SurfaceCodeNVFP4Bytes.T_osteane_direct_0
import SurfaceCodeNVFP4Bytes.T_osteane_direct_6
import SurfaceCodeNVFP4Bytes.T_osteane_direct_12
import SurfaceCodeNVFP4Bytes.T_osteane_direct_18
import SurfaceCodeNVFP4Bytes.T_fin_steane_direct
import SurfaceCodeNVFP4Bytes.T_nib_steane_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_dsteane_direct : LowerL3.emit (signTC steane) 7 (((stages steane).2.1).drop 0) st0 = some (dall_steane_direct, ds_steane_direct_0) := (emit_split (signTC steane) 7 ((stages steane).2.1) 0 64 _ _ _ _ _ T_dsteane_direct_0 (emit_end (signTC steane) 7 ((stages steane).2.1) 64 ds_steane_direct_0 (by decide +kernel)))
theorem H_dsteane_direct : LowerL3.emit (signTC steane) 7 ((stages steane).2.1) st0 = some (dall_steane_direct, ds_steane_direct_0) := by
  have h := C_dsteane_direct
  rwa [List.drop_zero] at h
theorem C_osteane_direct : LowerL3.emit dall_steane_direct 8 (((stages steane).2.2).drop 0) ds_steane_direct_0 = some (oall_steane_direct, os_steane_direct_18) := (emit_split dall_steane_direct 8 ((stages steane).2.2) 0 6 _ _ _ _ _ T_osteane_direct_0 (emit_split dall_steane_direct 8 ((stages steane).2.2) 6 6 _ _ _ _ _ T_osteane_direct_6 (emit_split dall_steane_direct 8 ((stages steane).2.2) 12 6 _ _ _ _ _ T_osteane_direct_12 (emit_split dall_steane_direct 8 ((stages steane).2.2) 18 2 _ _ _ _ _ T_osteane_direct_18 (emit_end dall_steane_direct 8 ((stages steane).2.2) 20 os_steane_direct_18 (by decide +kernel))))))
theorem H_osteane_direct : LowerL3.emit dall_steane_direct 8 ((stages steane).2.2) ds_steane_direct_0 = some (oall_steane_direct, os_steane_direct_18) := by
  have h := C_osteane_direct
  rwa [List.drop_zero] at h
theorem LOWER_steane_direct : lowerNibbles steane true = decodeRows lit_steane_direct := by
  have hf : front steane true = some (signTC steane, st0) := rfl
  have e := lowerL_eq steane true _ _ _ _ _ _ _ hf H_dsteane_direct H_osteane_direct T_fin_steane_direct
  unfold lowerNibbles
  rw [e]
  exact T_nib_steane_direct

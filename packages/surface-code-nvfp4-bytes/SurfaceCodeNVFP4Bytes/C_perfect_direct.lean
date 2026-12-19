import SurfaceCodeNVFP4Bytes.T_dperfect_direct_0
import SurfaceCodeNVFP4Bytes.T_operfect_direct_0
import SurfaceCodeNVFP4Bytes.T_operfect_direct_6
import SurfaceCodeNVFP4Bytes.T_operfect_direct_12
import SurfaceCodeNVFP4Bytes.T_fin_perfect_direct
import SurfaceCodeNVFP4Bytes.T_nib_perfect_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_dperfect_direct : LowerL3.emit (signTC perfect) 7 (((stages perfect).2.1).drop 0) st0 = some (dall_perfect_direct, ds_perfect_direct_0) := (emit_split (signTC perfect) 7 ((stages perfect).2.1) 0 16 _ _ _ _ _ T_dperfect_direct_0 (emit_end (signTC perfect) 7 ((stages perfect).2.1) 16 ds_perfect_direct_0 (by decide +kernel)))
theorem H_dperfect_direct : LowerL3.emit (signTC perfect) 7 ((stages perfect).2.1) st0 = some (dall_perfect_direct, ds_perfect_direct_0) := by
  have h := C_dperfect_direct
  rwa [List.drop_zero] at h
theorem C_operfect_direct : LowerL3.emit dall_perfect_direct 8 (((stages perfect).2.2).drop 0) ds_perfect_direct_0 = some (oall_perfect_direct, os_perfect_direct_12) := (emit_split dall_perfect_direct 8 ((stages perfect).2.2) 0 6 _ _ _ _ _ T_operfect_direct_0 (emit_split dall_perfect_direct 8 ((stages perfect).2.2) 6 6 _ _ _ _ _ T_operfect_direct_6 (emit_split dall_perfect_direct 8 ((stages perfect).2.2) 12 2 _ _ _ _ _ T_operfect_direct_12 (emit_end dall_perfect_direct 8 ((stages perfect).2.2) 14 os_perfect_direct_12 (by decide +kernel)))))
theorem H_operfect_direct : LowerL3.emit dall_perfect_direct 8 ((stages perfect).2.2) ds_perfect_direct_0 = some (oall_perfect_direct, os_perfect_direct_12) := by
  have h := C_operfect_direct
  rwa [List.drop_zero] at h
theorem LOWER_perfect_direct : lowerNibbles perfect true = decodeRows lit_perfect_direct := by
  have hf : front perfect true = some (signTC perfect, st0) := rfl
  have e := lowerL_eq perfect true _ _ _ _ _ _ _ hf H_dperfect_direct H_operfect_direct T_fin_perfect_direct
  unfold lowerNibbles
  rw [e]
  exact T_nib_perfect_direct

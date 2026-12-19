import SurfaceCodeNVFP4Bytes.T_pperfect_full_0
import SurfaceCodeNVFP4Bytes.T_pperfect_full_2
import SurfaceCodeNVFP4Bytes.T_pperfect_full_4
import SurfaceCodeNVFP4Bytes.T_pperfect_full_6
import SurfaceCodeNVFP4Bytes.T_dperfect_full_0
import SurfaceCodeNVFP4Bytes.T_operfect_full_0
import SurfaceCodeNVFP4Bytes.T_operfect_full_6
import SurfaceCodeNVFP4Bytes.T_operfect_full_12
import SurfaceCodeNVFP4Bytes.T_fin_perfect_full
import SurfaceCodeNVFP4Bytes.T_nib_perfect_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_pperfect_full : LowerL3.emit (argTC perfect) 4 (((stages perfect).1).drop 0) st0 = some (pall_perfect_full, ps_perfect_full_6) := (emit_split (argTC perfect) 4 ((stages perfect).1) 0 2 _ _ _ _ _ T_pperfect_full_0 (emit_split (argTC perfect) 4 ((stages perfect).1) 2 2 _ _ _ _ _ T_pperfect_full_2 (emit_split (argTC perfect) 4 ((stages perfect).1) 4 2 _ _ _ _ _ T_pperfect_full_4 (emit_split (argTC perfect) 4 ((stages perfect).1) 6 2 _ _ _ _ _ T_pperfect_full_6 (emit_end (argTC perfect) 4 ((stages perfect).1) 8 ps_perfect_full_6 (by decide +kernel))))))
theorem H_pperfect_full : LowerL3.emit (argTC perfect) 4 ((stages perfect).1) st0 = some (pall_perfect_full, ps_perfect_full_6) := by
  have h := C_pperfect_full
  rwa [List.drop_zero] at h
theorem C_dperfect_full : LowerL3.emit pall_perfect_full 7 (((stages perfect).2.1).drop 0) ps_perfect_full_6 = some (dall_perfect_full, ds_perfect_full_0) := (emit_split pall_perfect_full 7 ((stages perfect).2.1) 0 16 _ _ _ _ _ T_dperfect_full_0 (emit_end pall_perfect_full 7 ((stages perfect).2.1) 16 ds_perfect_full_0 (by decide +kernel)))
theorem H_dperfect_full : LowerL3.emit pall_perfect_full 7 ((stages perfect).2.1) ps_perfect_full_6 = some (dall_perfect_full, ds_perfect_full_0) := by
  have h := C_dperfect_full
  rwa [List.drop_zero] at h
theorem C_operfect_full : LowerL3.emit dall_perfect_full 8 (((stages perfect).2.2).drop 0) ds_perfect_full_0 = some (oall_perfect_full, os_perfect_full_12) := (emit_split dall_perfect_full 8 ((stages perfect).2.2) 0 6 _ _ _ _ _ T_operfect_full_0 (emit_split dall_perfect_full 8 ((stages perfect).2.2) 6 6 _ _ _ _ _ T_operfect_full_6 (emit_split dall_perfect_full 8 ((stages perfect).2.2) 12 2 _ _ _ _ _ T_operfect_full_12 (emit_end dall_perfect_full 8 ((stages perfect).2.2) 14 os_perfect_full_12 (by decide +kernel)))))
theorem H_operfect_full : LowerL3.emit dall_perfect_full 8 ((stages perfect).2.2) ds_perfect_full_0 = some (oall_perfect_full, os_perfect_full_12) := by
  have h := C_operfect_full
  rwa [List.drop_zero] at h
theorem LOWER_perfect_full : lowerNibbles perfect false = decodeRows lit_perfect_full := by
  have hf := (H_pperfect_full : front perfect false = some (_, _))
  have e := lowerL_eq perfect false _ _ _ _ _ _ _ hf H_dperfect_full H_operfect_full T_fin_perfect_full
  unfold lowerNibbles
  rw [e]
  exact T_nib_perfect_full

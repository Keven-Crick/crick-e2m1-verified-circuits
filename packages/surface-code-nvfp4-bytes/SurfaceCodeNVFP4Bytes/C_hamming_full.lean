import SurfaceCodeNVFP4Bytes.T_phamming_full_0
import SurfaceCodeNVFP4Bytes.T_phamming_full_2
import SurfaceCodeNVFP4Bytes.T_phamming_full_4
import SurfaceCodeNVFP4Bytes.T_phamming_full_6
import SurfaceCodeNVFP4Bytes.T_dhamming_full_0
import SurfaceCodeNVFP4Bytes.T_dhamming_full_64
import SurfaceCodeNVFP4Bytes.T_dhamming_full_128
import SurfaceCodeNVFP4Bytes.T_dhamming_full_192
import SurfaceCodeNVFP4Bytes.T_ohamming_full_0
import SurfaceCodeNVFP4Bytes.T_ohamming_full_6
import SurfaceCodeNVFP4Bytes.T_ohamming_full_12
import SurfaceCodeNVFP4Bytes.T_ohamming_full_18
import SurfaceCodeNVFP4Bytes.T_ohamming_full_24
import SurfaceCodeNVFP4Bytes.T_ohamming_full_30
import SurfaceCodeNVFP4Bytes.T_ohamming_full_36
import SurfaceCodeNVFP4Bytes.T_fin_hamming_full
import SurfaceCodeNVFP4Bytes.T_nib_hamming_full
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_phamming_full : LowerL3.emit (argTC hamming) 4 (((stages hamming).1).drop 0) st0 = some (pall_hamming_full, ps_hamming_full_6) := (emit_split (argTC hamming) 4 ((stages hamming).1) 0 2 _ _ _ _ _ T_phamming_full_0 (emit_split (argTC hamming) 4 ((stages hamming).1) 2 2 _ _ _ _ _ T_phamming_full_2 (emit_split (argTC hamming) 4 ((stages hamming).1) 4 2 _ _ _ _ _ T_phamming_full_4 (emit_split (argTC hamming) 4 ((stages hamming).1) 6 2 _ _ _ _ _ T_phamming_full_6 (emit_end (argTC hamming) 4 ((stages hamming).1) 8 ps_hamming_full_6 (by decide +kernel))))))
theorem H_phamming_full : LowerL3.emit (argTC hamming) 4 ((stages hamming).1) st0 = some (pall_hamming_full, ps_hamming_full_6) := by
  have h := C_phamming_full
  rwa [List.drop_zero] at h
theorem C_dhamming_full : LowerL3.emit pall_hamming_full 7 (((stages hamming).2.1).drop 0) ps_hamming_full_6 = some (dall_hamming_full, ds_hamming_full_192) := (emit_split pall_hamming_full 7 ((stages hamming).2.1) 0 64 _ _ _ _ _ T_dhamming_full_0 (emit_split pall_hamming_full 7 ((stages hamming).2.1) 64 64 _ _ _ _ _ T_dhamming_full_64 (emit_split pall_hamming_full 7 ((stages hamming).2.1) 128 64 _ _ _ _ _ T_dhamming_full_128 (emit_split pall_hamming_full 7 ((stages hamming).2.1) 192 64 _ _ _ _ _ T_dhamming_full_192 (emit_end pall_hamming_full 7 ((stages hamming).2.1) 256 ds_hamming_full_192 (by decide +kernel))))))
theorem H_dhamming_full : LowerL3.emit pall_hamming_full 7 ((stages hamming).2.1) ps_hamming_full_6 = some (dall_hamming_full, ds_hamming_full_192) := by
  have h := C_dhamming_full
  rwa [List.drop_zero] at h
theorem C_ohamming_full : LowerL3.emit dall_hamming_full 8 (((stages hamming).2.2).drop 0) ds_hamming_full_192 = some (oall_hamming_full, os_hamming_full_36) := (emit_split dall_hamming_full 8 ((stages hamming).2.2) 0 6 _ _ _ _ _ T_ohamming_full_0 (emit_split dall_hamming_full 8 ((stages hamming).2.2) 6 6 _ _ _ _ _ T_ohamming_full_6 (emit_split dall_hamming_full 8 ((stages hamming).2.2) 12 6 _ _ _ _ _ T_ohamming_full_12 (emit_split dall_hamming_full 8 ((stages hamming).2.2) 18 6 _ _ _ _ _ T_ohamming_full_18 (emit_split dall_hamming_full 8 ((stages hamming).2.2) 24 6 _ _ _ _ _ T_ohamming_full_24 (emit_split dall_hamming_full 8 ((stages hamming).2.2) 30 6 _ _ _ _ _ T_ohamming_full_30 (emit_split dall_hamming_full 8 ((stages hamming).2.2) 36 2 _ _ _ _ _ T_ohamming_full_36 (emit_end dall_hamming_full 8 ((stages hamming).2.2) 38 os_hamming_full_36 (by decide +kernel)))))))))
theorem H_ohamming_full : LowerL3.emit dall_hamming_full 8 ((stages hamming).2.2) ds_hamming_full_192 = some (oall_hamming_full, os_hamming_full_36) := by
  have h := C_ohamming_full
  rwa [List.drop_zero] at h
theorem LOWER_hamming_full : lowerNibbles hamming false = decodeRows lit_hamming_full := by
  have hf := (H_phamming_full : front hamming false = some (_, _))
  have e := lowerL_eq hamming false _ _ _ _ _ _ _ hf H_dhamming_full H_ohamming_full T_fin_hamming_full
  unfold lowerNibbles
  rw [e]
  exact T_nib_hamming_full

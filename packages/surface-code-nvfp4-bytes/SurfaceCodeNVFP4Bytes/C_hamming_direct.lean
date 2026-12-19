import SurfaceCodeNVFP4Bytes.T_dhamming_direct_0
import SurfaceCodeNVFP4Bytes.T_dhamming_direct_64
import SurfaceCodeNVFP4Bytes.T_dhamming_direct_128
import SurfaceCodeNVFP4Bytes.T_dhamming_direct_192
import SurfaceCodeNVFP4Bytes.T_ohamming_direct_0
import SurfaceCodeNVFP4Bytes.T_ohamming_direct_6
import SurfaceCodeNVFP4Bytes.T_ohamming_direct_12
import SurfaceCodeNVFP4Bytes.T_ohamming_direct_18
import SurfaceCodeNVFP4Bytes.T_ohamming_direct_24
import SurfaceCodeNVFP4Bytes.T_ohamming_direct_30
import SurfaceCodeNVFP4Bytes.T_ohamming_direct_36
import SurfaceCodeNVFP4Bytes.T_fin_hamming_direct
import SurfaceCodeNVFP4Bytes.T_nib_hamming_direct
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
theorem C_dhamming_direct : LowerL3.emit (signTC hamming) 7 (((stages hamming).2.1).drop 0) st0 = some (dall_hamming_direct, ds_hamming_direct_192) := (emit_split (signTC hamming) 7 ((stages hamming).2.1) 0 64 _ _ _ _ _ T_dhamming_direct_0 (emit_split (signTC hamming) 7 ((stages hamming).2.1) 64 64 _ _ _ _ _ T_dhamming_direct_64 (emit_split (signTC hamming) 7 ((stages hamming).2.1) 128 64 _ _ _ _ _ T_dhamming_direct_128 (emit_split (signTC hamming) 7 ((stages hamming).2.1) 192 64 _ _ _ _ _ T_dhamming_direct_192 (emit_end (signTC hamming) 7 ((stages hamming).2.1) 256 ds_hamming_direct_192 (by decide +kernel))))))
theorem H_dhamming_direct : LowerL3.emit (signTC hamming) 7 ((stages hamming).2.1) st0 = some (dall_hamming_direct, ds_hamming_direct_192) := by
  have h := C_dhamming_direct
  rwa [List.drop_zero] at h
theorem C_ohamming_direct : LowerL3.emit dall_hamming_direct 8 (((stages hamming).2.2).drop 0) ds_hamming_direct_192 = some (oall_hamming_direct, os_hamming_direct_36) := (emit_split dall_hamming_direct 8 ((stages hamming).2.2) 0 6 _ _ _ _ _ T_ohamming_direct_0 (emit_split dall_hamming_direct 8 ((stages hamming).2.2) 6 6 _ _ _ _ _ T_ohamming_direct_6 (emit_split dall_hamming_direct 8 ((stages hamming).2.2) 12 6 _ _ _ _ _ T_ohamming_direct_12 (emit_split dall_hamming_direct 8 ((stages hamming).2.2) 18 6 _ _ _ _ _ T_ohamming_direct_18 (emit_split dall_hamming_direct 8 ((stages hamming).2.2) 24 6 _ _ _ _ _ T_ohamming_direct_24 (emit_split dall_hamming_direct 8 ((stages hamming).2.2) 30 6 _ _ _ _ _ T_ohamming_direct_30 (emit_split dall_hamming_direct 8 ((stages hamming).2.2) 36 2 _ _ _ _ _ T_ohamming_direct_36 (emit_end dall_hamming_direct 8 ((stages hamming).2.2) 38 os_hamming_direct_36 (by decide +kernel)))))))))
theorem H_ohamming_direct : LowerL3.emit dall_hamming_direct 8 ((stages hamming).2.2) ds_hamming_direct_192 = some (oall_hamming_direct, os_hamming_direct_36) := by
  have h := C_ohamming_direct
  rwa [List.drop_zero] at h
theorem LOWER_hamming_direct : lowerNibbles hamming true = decodeRows lit_hamming_direct := by
  have hf : front hamming true = some (signTC hamming, st0) := rfl
  have e := lowerL_eq hamming true _ _ _ _ _ _ _ hf H_dhamming_direct H_ohamming_direct T_fin_hamming_direct
  unfold lowerNibbles
  rw [e]
  exact T_nib_hamming_direct

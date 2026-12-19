# SurfaceCodeNVFP4 schema 2

## Inputs and outputs

Each sample is a packed unsigned 64-bit integer. All data are little endian. Let m=2n be the number of frame bits and r be the number of checks. In the full network, input bits 0 through m−1 hold the frame. The next r bits are optional sign flips. Frame site i uses bits 2i for X and 2i+1 for Z, with the pair 11 indicating Y. In the direct network supply the r measured sign bits starting at bit zero, with no frame. A sign bit of one denotes a negative sign relative to the stabilizer convention. Zero unused high bits.

The result always holds r syndrome bits starting at bit zero and m correction bits starting at bit r. For an original golden triple [x,s,c], supply x to the full network and require the integer s + (c shifted left by r). For sign-only tests use s as the entire input. A direct four-layer call does not accept a raw Pauli frame.

The v0.4 stream placed the first input bit at wire 1 and wrote the response one row later. For an old harness, take the packed input starting at wire 1 on row t, call the new network, and scatter the returned syndrome and recovery fields to their old wire ranges on row t+1. That shift belongs to the compatibility wrapper. The new kernel consumes one sample and emits one result with no dummy token. The original vectors.json stays unchanged.

## Matrix files

Both weights/ and weights/signs/ are self-contained sets. The former contains eight matrices per code. The latter contains four. Order is surface, perfect, steane and hamming.

| Code | Full input bits | Sign bits | Full output widths, including readout | Sign-only output widths |
|---|---:|---:|---|---|
| surface | 26 | 8 | 32, 20, 12, 8, 16, 32, 256, 26 | 16, 32, 256, 26 |
| perfect | 14 | 4 | 19, 11, 8, 4, 8, 16, 16, 14 | 8, 16, 16, 14 |
| steane | 20 | 6 | 26, 14, 12, 6, 12, 20, 64, 20 | 12, 20, 64, 20 |
| hamming | 38 | 8 | 62, 34, 18, 16, 16, 32, 256, 38 | 16, 32, 256, 38 |

* layout.json gives the mode and layer records. Each layer computes ReLU(W [x,1]) with no residual. All input coordinates are from the preceding layer. Matrix rows are contiguous. cols includes the bias column and stride counts padded elements, rounded up to a multiple of 32.
* dense.e2m1 stores the earlier scalar in the low nibble. Codes 0, 2 and 10 signify zero, one and minus one. Every padded element is zero.
* block.e4m3 stores one byte 0x38 per 16 padded elements. tensor.f32le stores one FP32 unit per matrix. The code uses unit activation scales. The three offsets in layout.json count bytes in the respective files.
* launch.u32le mirrors each layer as four unsigned little-endian 32-bit values in network and layer order. These are dense byte offset, output rows, input width **excluding** bias, and stride in elements. Its size is 512 bytes for the full network or 256 bytes for the direct network.
* readback.py --gpu-inputs DIR emits per-network files with pairs of uint64 words in the order input, expected result. Only the inputs enter device memory. Full-path cases concatenate the original frame set, all measured signs with zero frame, and the 704 golden cases divided by code. The files in DIR/signs contain only the 592 measured signs divided by code.

## Device packing

single_shot.cu validates the launcher and unit scales, pads rows to instruction tiles and repacks once outside timing. Each warp computes 16 output rows, with the same input vector in all eight B columns. Lane l reads weight row group floor(l/4), then that row plus eight. Its K offset within the low half is 8 times (l mod 4). The four A words in order are low-half low-row, low-half high-row, high-half low-row and high-half high-row. The two B words use the two K halves with the same within-half offset. Each word has eight earlier-low nibbles. Final readout has zero bias and drops an empty bias-only K tile when the logical input width is divisible by 64. All eight or four stages execute inside one CTA. Device-specific register and instruction correctness still needs the supplied physical replay.

import SurfaceCodeNVFP4Bytes.LowerL3
open SurfaceCodeNVFP4 SurfaceCodeNVFP4.Shallow LowerL3
set_option maxRecDepth 16000
noncomputable def dx_perfect_direct_0 : List TC := [⟨some 7,[(1,1)]⟩,⟨some 7,[(2,1)]⟩,⟨some 7,[(3,1)]⟩,⟨some 7,[(4,1)]⟩,⟨some 7,[(5,1)]⟩,⟨some 7,[(6,1)]⟩,⟨some 7,[(7,1)]⟩,⟨some 7,[(8,1)]⟩,⟨some 7,[(9,1)]⟩,⟨some 7,[(10,1)]⟩,⟨some 7,[(11,1)]⟩,⟨some 7,[(12,1)]⟩,⟨some 7,[(13,1)]⟩,⟨some 7,[(14,1)]⟩,⟨some 7,[(15,1)]⟩,⟨some 7,[(16,1)]⟩]
noncomputable def ds_perfect_direct_0 : St := extend st0 [[],[],[],[],[[(0,1),(1,(-1)),(2,(-1))],[(0,1),(3,(-1)),(4,(-1))],[(1,1),(2,(-1))],[(1,(-1)),(2,1)],[(0,(-1)),(1,1),(2,1)],[(3,1),(4,(-1))],[(3,(-1)),(4,1)],[(0,(-1)),(3,1),(4,1)]],[[(0,(-1)),(1,1),(2,1)],[(0,(-1)),(2,1),(3,1)],[(0,(-1)),(2,1),(4,1)],[(0,(-1)),(2,1),(5,1)],[(0,(-1)),(1,1),(6,1)],[(0,(-1)),(3,1),(6,1)],[(0,(-1)),(4,1),(6,1)],[(0,(-1)),(5,1),(6,1)],[(0,(-1)),(1,1),(7,1)],[(0,(-1)),(3,1),(7,1)],[(0,(-1)),(4,1),(7,1)],[(0,(-1)),(5,1),(7,1)],[(0,(-1)),(1,1),(8,1)],[(0,(-1)),(3,1),(8,1)],[(0,(-1)),(4,1),(8,1)],[(0,(-1)),(5,1),(8,1)]],[[(1,1)],[(2,1)],[(3,1)],[(4,1)],[(5,1)],[(6,1)],[(7,1)],[(8,1)],[(9,1)],[(10,1)],[(11,1)],[(12,1)],[(13,1)],[(14,1)],[(15,1)],[(16,1)]],[]]
noncomputable def dall_perfect_direct : List TC := (dx_perfect_direct_0 ++ [])
noncomputable def ox_perfect_direct_0 : List TC := [⟨some 8,[(1,1)]⟩,⟨some 8,[(2,1)]⟩,⟨some 8,[(3,1)]⟩,⟨some 8,[(4,1)]⟩,⟨some 8,[(5,1)]⟩,⟨some 8,[(6,1)]⟩]
noncomputable def os_perfect_direct_0 : St := extend ds_perfect_direct_0 [[],[],[],[],[],[],[],[[(2,1),(4,1),(6,1),(8,1),(10,1),(12,1),(14,1),(16,1)],[(3,1),(4,1),(7,1),(8,1),(11,1),(12,1),(15,1),(16,1)],[(5,1),(6,1),(7,1),(8,1),(13,1),(14,1),(15,1),(16,1)],[(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1)],[(9,1),(14,1)],[(6,1),(14,1)]]]
noncomputable def ox_perfect_direct_6 : List TC := [⟨some 8,[(7,1)]⟩,⟨some 8,[(8,1)]⟩,⟨some 8,[(9,1)]⟩,⟨some 8,[(10,1)]⟩,⟨some 8,[(11,1)]⟩,⟨some 8,[(12,1)]⟩]
noncomputable def os_perfect_direct_6 : St := extend os_perfect_direct_0 [[],[],[],[],[],[],[],[[(2,1),(12,1)],[(11,1),(12,1)],[(4,1),(8,1)],[(5,1),(8,1)],[(7,1),(16,1)],[(10,1),(16,1)]]]
noncomputable def ox_perfect_direct_12 : List TC := [⟨some 8,[(13,1)]⟩,⟨some 8,[(14,1)]⟩]
noncomputable def os_perfect_direct_12 : St := extend os_perfect_direct_6 [[],[],[],[],[],[],[],[[(13,1),(15,1)],[(3,1),(15,1)]]]
noncomputable def oall_perfect_direct : List TC := (ox_perfect_direct_0 ++ (ox_perfect_direct_6 ++ (ox_perfect_direct_12 ++ [])))
noncomputable def fin_perfect_direct : St := os_perfect_direct_12

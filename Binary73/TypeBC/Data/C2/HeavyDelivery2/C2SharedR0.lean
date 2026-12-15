import Binary73.TypeBC.Data.C2.HeavyDelivery.SparsePairs
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace SharedR0
theorem v0 : pairMask d false 0 1 0x40000 = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := sparsePair_eq d false 0 1 0x40000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff [18] (by decide +kernel) (by decide +kernel)
def p0 : Op d := Prepared.pair d false 0 1 0x40000 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff (by unfold pairAllowed; decide) v0
theorem v1 : pairMask d false 0 1 0x120001 = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := sparsePair_eq d false 0 1 0x120001 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff [0, 16, 2] (by decide +kernel) (by decide +kernel)
def p1 : Op d := Prepared.pair d false 0 1 0x120001 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff (by unfold pairAllowed; decide) v1
theorem v2 : pairMask d false 0 1 0x880008 = 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff := sparsePair_eq d false 0 1 0x880008 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff [3, 15, 3] (by decide +kernel) (by decide +kernel)
def p2 : Op d := Prepared.pair d false 0 1 0x880008 0xabfeeeaa0176abff77fffeeeabff55ff775500bb55ffbbffff7755ff (by unfold pairAllowed; decide) v2
theorem v3 : pairMask d false 0 1 0x4000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 1 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [26] (by decide +kernel) (by decide +kernel)
def p3 : Op d := Prepared.pair d false 0 1 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v3
theorem v4 : pairMask d false 0 1 0x10200022 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 0 1 0x10200022 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p4 : Op d := Prepared.pair d false 0 1 0x10200022 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v4
theorem v5 : pairMask d false 0 1 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 1 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p5 : Op d := Prepared.pair d false 0 1 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v5
theorem v6 : pairMask d false 0 1 0x81000110 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 0 1 0x81000110 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [4, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p6 : Op d := Prepared.pair d false 0 1 0x81000110 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v6
theorem v7 : pairMask d false 0 1 0x108000200 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 1 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [9, 17, 4] (by decide +kernel) (by decide +kernel)
def p7 : Op d := Prepared.pair d false 0 1 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v7
theorem v8 : pairMask d false 0 1 0x200000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 0 1 0x200000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [33] (by decide +kernel) (by decide +kernel)
def p8 : Op d := Prepared.pair d false 0 1 0x200000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v8
theorem v9 : pairMask d false 0 1 0x12000000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 1 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [37, 2] (by decide +kernel) (by decide +kernel)
def p9 : Op d := Prepared.pair d false 0 1 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v9
theorem v10 : pairMask d false 0 1 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 1 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p10 : Op d := Prepared.pair d false 0 1 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v10
theorem v11 : pairMask d false 0 2 0x4000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 2 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [26] (by decide +kernel) (by decide +kernel)
def p11 : Op d := Prepared.pair d false 0 2 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v11
theorem v12 : pairMask d false 0 2 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 2 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p12 : Op d := Prepared.pair d false 0 2 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v12
theorem v13 : pairMask d false 0 2 0x108000200 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 2 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [9, 17, 4] (by decide +kernel) (by decide +kernel)
def p13 : Op d := Prepared.pair d false 0 2 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v13
theorem v14 : pairMask d false 0 2 0x12000000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 2 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [37, 2] (by decide +kernel) (by decide +kernel)
def p14 : Op d := Prepared.pair d false 0 2 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v14
theorem v15 : pairMask d false 0 3 0x4000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 3 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [26] (by decide +kernel) (by decide +kernel)
def p15 : Op d := Prepared.pair d false 0 3 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v15
theorem v16 : pairMask d false 0 3 0x10200022 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 0 3 0x10200022 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p16 : Op d := Prepared.pair d false 0 3 0x10200022 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v16
theorem v17 : pairMask d false 0 3 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 3 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p17 : Op d := Prepared.pair d false 0 3 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v17
theorem v18 : pairMask d false 0 3 0x108000200 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 3 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [9, 17, 4] (by decide +kernel) (by decide +kernel)
def p18 : Op d := Prepared.pair d false 0 3 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v18
theorem v19 : pairMask d false 0 3 0x200000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 0 3 0x200000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [33] (by decide +kernel) (by decide +kernel)
def p19 : Op d := Prepared.pair d false 0 3 0x200000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v19
theorem v20 : pairMask d false 0 3 0x12000000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 3 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [37, 2] (by decide +kernel) (by decide +kernel)
def p20 : Op d := Prepared.pair d false 0 3 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v20
theorem v21 : pairMask d false 0 3 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 3 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p21 : Op d := Prepared.pair d false 0 3 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v21
theorem v22 : pairMask d false 0 4 0x4000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 4 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [26] (by decide +kernel) (by decide +kernel)
def p22 : Op d := Prepared.pair d false 0 4 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v22
theorem v23 : pairMask d false 0 4 0x10200022 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 4 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p23 : Op d := Prepared.pair d false 0 4 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v23
theorem v24 : pairMask d false 0 4 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 4 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p24 : Op d := Prepared.pair d false 0 4 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v24
theorem v25 : pairMask d false 0 4 0x108000200 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 4 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [9, 17, 4] (by decide +kernel) (by decide +kernel)
def p25 : Op d := Prepared.pair d false 0 4 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v25
theorem v26 : pairMask d false 0 4 0x12000000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 4 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [37, 2] (by decide +kernel) (by decide +kernel)
def p26 : Op d := Prepared.pair d false 0 4 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v26
theorem v27 : pairMask d false 0 4 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 4 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p27 : Op d := Prepared.pair d false 0 4 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v27
theorem v28 : pairMask d false 0 5 0x4000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 5 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [26] (by decide +kernel) (by decide +kernel)
def p28 : Op d := Prepared.pair d false 0 5 0x4000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v28
theorem v29 : pairMask d false 0 5 0x10200022 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 5 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p29 : Op d := Prepared.pair d false 0 5 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v29
theorem v30 : pairMask d false 0 5 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 5 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p30 : Op d := Prepared.pair d false 0 5 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v30
theorem v31 : pairMask d false 0 5 0x108000200 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 5 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [9, 17, 4] (by decide +kernel) (by decide +kernel)
def p31 : Op d := Prepared.pair d false 0 5 0x108000200 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v31
theorem v32 : pairMask d false 0 5 0x12000000000 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 5 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [37, 2] (by decide +kernel) (by decide +kernel)
def p32 : Op d := Prepared.pair d false 0 5 0x12000000000 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v32
theorem v33 : pairMask d false 0 5 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 5 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p33 : Op d := Prepared.pair d false 0 5 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v33
theorem v34 : pairMask d false 0 6 0x4000000 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 6 0x4000000 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [26] (by decide +kernel) (by decide +kernel)
def p34 : Op d := Prepared.pair d false 0 6 0x4000000 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v34
theorem v35 : pairMask d false 0 6 0x22000040 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 6 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p35 : Op d := Prepared.pair d false 0 6 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v35
theorem v36 : pairMask d false 0 6 0x108000200 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 6 0x108000200 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [9, 17, 4] (by decide +kernel) (by decide +kernel)
def p36 : Op d := Prepared.pair d false 0 6 0x108000200 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v36
theorem v37 : pairMask d false 0 6 0x12000000000 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 6 0x12000000000 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [37, 2] (by decide +kernel) (by decide +kernel)
def p37 : Op d := Prepared.pair d false 0 6 0x12000000000 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v37
end SharedR0
end Binary73.TypeBC.Data.C2

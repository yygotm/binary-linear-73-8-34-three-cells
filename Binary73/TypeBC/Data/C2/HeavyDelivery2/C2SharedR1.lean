import Binary73.TypeBC.Data.C2.HeavyDelivery.SparsePairs
import Binary73.TypeBC.Data.C2.D
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace SharedR1
theorem v0 : pairMask d false 0 7 0x10200022 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 7 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p0 : Op d := Prepared.pair d false 0 7 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v0
theorem v1 : pairMask d false 0 7 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 7 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p1 : Op d := Prepared.pair d false 0 7 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v1
theorem v2 : pairMask d false 0 7 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 7 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p2 : Op d := Prepared.pair d false 0 7 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v2
theorem v3 : pairMask d false 0 8 0x10200022 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 8 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p3 : Op d := Prepared.pair d false 0 8 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v3
theorem v4 : pairMask d false 0 8 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 8 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p4 : Op d := Prepared.pair d false 0 8 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v4
theorem v5 : pairMask d false 0 8 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 8 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p5 : Op d := Prepared.pair d false 0 8 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v5
theorem v6 : pairMask d false 0 9 0x10200022 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 9 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p6 : Op d := Prepared.pair d false 0 9 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v6
theorem v7 : pairMask d false 0 9 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 9 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p7 : Op d := Prepared.pair d false 0 9 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v7
theorem v8 : pairMask d false 0 9 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 9 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p8 : Op d := Prepared.pair d false 0 9 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v8
theorem v9 : pairMask d false 0 10 0x22000040 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 10 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p9 : Op d := Prepared.pair d false 0 10 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v9
theorem v10 : pairMask d false 0 11 0x10200022 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 11 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [1, 3, 15, 6] (by decide +kernel) (by decide +kernel)
def p10 : Op d := Prepared.pair d false 0 11 0x10200022 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v10
theorem v11 : pairMask d false 0 11 0x22000040 = 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 := sparsePair_eq d false 0 11 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p11 : Op d := Prepared.pair d false 0 11 0x22000040 0x154011155fe895400880001115400aa0088aaff44aa0044000088aa00 (by unfold pairAllowed; decide) v11
theorem v12 : pairMask d false 0 11 0x12200000000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 0 11 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [33, 3, 2] (by decide +kernel) (by decide +kernel)
def p12 : Op d := Prepared.pair d false 0 11 0x12200000000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v12
theorem v13 : pairMask d false 0 12 0x22000040 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 12 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p13 : Op d := Prepared.pair d false 0 12 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v13
theorem v14 : pairMask d false 0 13 0x22000040 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 13 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p14 : Op d := Prepared.pair d false 0 13 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v14
theorem v15 : pairMask d false 0 14 0x22000040 = 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 := sparsePair_eq d false 0 14 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 [6, 18, 3] (by decide +kernel) (by decide +kernel)
def p15 : Op d := Prepared.pair d false 0 14 0x22000040 0xa088aff44bf23e45022000400400222fc4fa14080200004205fa14080008280 (by unfold pairAllowed; decide) v15
theorem v16 : pairMask d false 1 3 0x100 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x100 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [8] (by decide +kernel) (by decide +kernel)
def p16 : Op d := Prepared.pair d false 1 3 0x100 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v16
theorem v17 : pairMask d false 1 3 0x2000400 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x2000400 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [10, 14] (by decide +kernel) (by decide +kernel)
def p17 : Op d := Prepared.pair d false 1 3 0x2000400 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v17
theorem v18 : pairMask d false 1 3 0x10000020000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x10000020000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [17, 22] (by decide +kernel) (by decide +kernel)
def p18 : Op d := Prepared.pair d false 1 3 0x10000020000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v18
theorem v19 : pairMask d false 1 3 0x2000000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x2000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [49] (by decide +kernel) (by decide +kernel)
def p19 : Op d := Prepared.pair d false 1 3 0x2000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v19
theorem v20 : pairMask d false 1 3 0x8000000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x8000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [51] (by decide +kernel) (by decide +kernel)
def p20 : Op d := Prepared.pair d false 1 3 0x8000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v20
theorem v21 : pairMask d false 1 3 0x10000010000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x10000010000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [40, 23] (by decide +kernel) (by decide +kernel)
def p21 : Op d := Prepared.pair d false 1 3 0x10000010000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v21
theorem v22 : pairMask d false 1 3 0x100000000000000000002 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x100000000000000000002 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [1, 78] (by decide +kernel) (by decide +kernel)
def p22 : Op d := Prepared.pair d false 1 3 0x100000000000000000002 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v22
theorem v23 : pairMask d false 1 3 0x2000000000000000000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x2000000000000000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [97] (by decide +kernel) (by decide +kernel)
def p23 : Op d := Prepared.pair d false 1 3 0x2000000000000000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v23
theorem v24 : pairMask d false 1 3 0x8000000000400000000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x8000000000400000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [58, 40] (by decide +kernel) (by decide +kernel)
def p24 : Op d := Prepared.pair d false 1 3 0x8000000000400000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v24
theorem v25 : pairMask d false 1 3 0x100000000000000000000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x100000000000000000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [104] (by decide +kernel) (by decide +kernel)
def p25 : Op d := Prepared.pair d false 1 3 0x100000000000000000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v25
theorem v26 : pairMask d false 1 3 0x2040000000000000000000000000102 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x2040000000000000000000000000102 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [1, 6, 105, 6] (by decide +kernel) (by decide +kernel)
def p26 : Op d := Prepared.pair d false 1 3 0x2040000000000000000000000000102 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v26
theorem v27 : pairMask d false 1 3 0x4000000000000000000000110000040000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x4000000000000000000000110000040000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [18, 21, 3, 89] (by decide +kernel) (by decide +kernel)
def p27 : Op d := Prepared.pair d false 1 3 0x4000000000000000000000110000040000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v27
theorem v28 : pairMask d false 1 3 0x8000000000000000110000000000040000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x8000000000000000110000000000040000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [18, 45, 3, 66] (by decide +kernel) (by decide +kernel)
def p28 : Op d := Prepared.pair d false 1 3 0x8000000000000000110000000000040000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v28
theorem v29 : pairMask d false 1 3 0x40008000100000000000008000000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x40008000100000000000008000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [51, 52, 18, 14] (by decide +kernel) (by decide +kernel)
def p29 : Op d := Prepared.pair d false 1 3 0x40008000100000000000008000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v29
theorem v30 : pairMask d false 1 3 0x200000200000c00000000000000010000010000060000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x200000200000c00000000000000010000010000060000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [17, 0, 21, 23, 65, 0, 21, 23] (by decide +kernel) (by decide +kernel)
def p30 : Op d := Prepared.pair d false 1 3 0x200000200000c00000000000000010000010000060000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v30
theorem v31 : pairMask d false 1 3 0x2200000000004800000000000000000000110000420000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x2200000000004800000000000000000000110000420000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [17, 4, 17, 3, 86, 2, 42, 3] (by decide +kernel) (by decide +kernel)
def p31 : Op d := Prepared.pair d false 1 3 0x2200000000004800000000000000000000110000420000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v31
theorem v32 : pairMask d false 1 3 0xc000010000010000000000010000000000000000000000000000 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0xc000010000010000000000010000000000000000000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [112, 47, 23, 21, 0] (by decide +kernel) (by decide +kernel)
def p32 : Op d := Prepared.pair d false 1 3 0xc000010000010000000000010000000000000000000000000000 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v32
theorem v33 : pairMask d false 1 3 0x40008000000000000000000000000000000000100000000000008 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x40008000000000000000000000000000000000100000000000008 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [3, 52, 138, 14] (by decide +kernel) (by decide +kernel)
def p33 : Op d := Prepared.pair d false 1 3 0x40008000000000000000000000000000000000100000000000008 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v33
theorem v34 : pairMask d false 1 3 0x8000002000008000000000002000400000100000400000000000100 = 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa := sparsePair_eq d false 1 3 0x8000002000008000000000002000400000100000400000000000100 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa [8, 49, 21, 25, 14, 49, 21, 25] (by decide +kernel) (by decide +kernel)
def p34 : Op d := Prepared.pair d false 1 3 0x8000002000008000000000002000400000100000400000000000100 0xab54ccaa0132ab55320154ccab5555aa6655009955aa9900aa6655aa (by unfold pairAllowed; decide) v34
theorem v35 : pairMask d false 1 4 0x100 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 1 4 0x100 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [8] (by decide +kernel) (by decide +kernel)
def p35 : Op d := Prepared.pair d false 1 4 0x100 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v35
theorem v36 : pairMask d false 1 4 0x2000400 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 1 4 0x2000400 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [10, 14] (by decide +kernel) (by decide +kernel)
def p36 : Op d := Prepared.pair d false 1 4 0x2000400 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v36
theorem v37 : pairMask d false 1 4 0x10000020000 = 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa := sparsePair_eq d false 1 4 0x10000020000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa [17, 22] (by decide +kernel) (by decide +kernel)
def p37 : Op d := Prepared.pair d false 1 4 0x10000020000 0x1ff55ddffffbbff55ba0155ddff55ffaaeeffffddffaadd00aaeeffaa (by unfold pairAllowed; decide) v37
end SharedR1
end Binary73.TypeBC.Data.C2

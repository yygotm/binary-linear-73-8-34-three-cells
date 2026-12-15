import Binary73.F2Check101
import Binary73.E8KeysA121
import Binary73.E8KeysB121
import Binary73.E8KeysC121
import Binary73.E8KeysD121
import Binary73.E8KeysE121

namespace Binary73.E8T0
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def shelves : List (Fin 256 × List Binary73.F2E2.Key) := [
  (12,block0),
  (24,block1),
  (36,block2),
  (48,block3),
  (60,block4),
  (72,block5),
  (92,block6),
  (96,block7),
  (108,block8),
  (108,block9),
  (108,block10),
  (108,block11),
  (108,block12),
  (116,block13),
  (120,block14),
  (120,block15),
  (120,block16),
  (120,block17),
  (120,block18),
  (132,block19),
  (144,block20),
  (156,block21),
  (156,block22),
  (156,block23),
  (156,block24),
  (156,block25),
  (172,block26),
  (180,block27),
  (180,block28),
  (180,block29),
  (180,block30),
  (180,block31),
  (184,block32),
  (192,block33),
  (204,block34),
  (212,block35),
  (216,block36),
  (216,block37),
  (216,block38),
  (216,block39),
  (216,block40),
  (228,block41),
  (228,block42),
  (228,block43),
  (228,block44),
  (228,block45),
  (232,block46),
  (240,block47),
  (252,block48)]

def survivors (b : Fin 256) : List Binary73.F2E2.Key :=
  (shelves.filter fun kv => decide (kv.1 = b)).flatMap Prod.snd

#check Binary73.E8T0.shelves
#check Binary73.E8T0.survivors

#print axioms Binary73.E8T0.shelves
#print axioms Binary73.E8T0.survivors

end Binary73.E8T0

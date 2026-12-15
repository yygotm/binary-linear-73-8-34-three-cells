import Binary73.F1Bands117
import Binary73.E6Bands119
import Binary73.F1Tables113
import Binary73.F2Rows101

namespace Binary73.E6T2
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def es2_2a : List Binary73.F2E2.Line := [(68,[3,0,2,1,2,3,1],[3,0,0,3,1,2,0,1,1,1,0,0,0,4,0,4]),
  (68,[2,0,1,1,3,3,2],[3,0,0,3,1,2,0,1,0,0,1,1,0,4,0,4]),
  (68,[2,0,3,1,1,3,2],[3,0,0,3,0,1,1,2,1,1,0,0,0,4,0,4]),
  (68,[1,0,2,1,2,3,3],[3,0,0,3,0,1,1,2,0,0,1,1,0,4,0,4]),
  (68,[3,1,3,0,1,3,1],[3,0,0,3,0,1,0,1,2,2,0,0,0,4,0,4]),
  (68,[2,1,2,0,2,3,2],[3,0,0,3,0,1,0,1,1,1,1,1,0,4,0,4]),
  (68,[1,1,1,0,3,3,3],[3,0,0,3,0,1,0,1,0,0,2,2,0,4,0,4]),
  (72,[3,3,3,2,3,2,0],[2,3,0,4,3,0,0,0,0,4,0,1,0,0,0,3]),
  (72,[2,2,3,2,2,1,0],[1,2,0,4,3,0,1,1,0,4,0,1,0,0,0,3]),
  (72,[2,3,2,1,3,1,0],[1,2,0,4,3,0,0,0,0,4,1,2,0,0,0,3]),
  (72,[3,2,2,1,2,2,0],[1,2,0,4,3,0,0,0,0,4,0,1,1,1,0,3]),
  (72,[1,1,3,2,1,0,0],[0,1,0,4,3,0,2,2,0,4,0,1,0,0,0,3]),
  (72,[1,2,2,1,2,0,0],[0,1,0,4,3,0,1,1,0,4,1,2,0,0,0,3]),
  (72,[2,1,2,1,1,1,0],[0,1,0,4,3,0,1,1,0,4,0,1,1,1,0,3]),
  (72,[1,3,1,0,3,0,0],[0,1,0,4,3,0,0,0,0,4,2,3,0,0,0,3]),
  (72,[2,2,1,0,2,1,0],[0,1,0,4,3,0,0,0,0,4,1,2,1,1,0,3]),
  (72,[3,1,1,0,1,2,0],[0,1,0,4,3,0,0,0,0,4,0,1,2,2,0,3])]

theorem piece2_2a : Binary73.F1E6.run ((jobs 2 Binary73.F1E7.bs2).take 400) = es2_2a := by decide +kernel

def es2_2b : List Binary73.F2E2.Line := []

theorem piece2_2b : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs2).drop 400).take 400) = es2_2b := by decide +kernel

def es2_2c : List Binary73.F2E2.Line := [(92,[0,1,3,2,3,2,3],[2,2,0,3,0,1,0,4,0,0,3,0,0,1,0,4]),
  (92,[0,0,2,2,3,1,2],[1,1,0,3,1,2,0,4,0,0,3,0,0,1,0,4]),
  (92,[0,1,3,1,2,1,2],[1,1,0,3,0,1,0,4,1,1,3,0,0,1,0,4]),
  (92,[0,0,2,1,2,2,3],[1,1,0,3,0,1,0,4,0,0,3,0,1,2,0,4]),
  (92,[0,0,2,1,2,0,1],[0,0,0,3,1,2,0,4,1,1,3,0,0,1,0,4]),
  (92,[0,1,3,0,1,0,1],[0,0,0,3,0,1,0,4,2,2,3,0,0,1,0,4]),
  (92,[0,0,2,0,1,1,2],[0,0,0,3,0,1,0,4,1,1,3,0,1,2,0,4])]

theorem piece2_2c : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs2).drop 400).drop 400) = es2_2c := by decide +kernel

def es2_2 : List Binary73.F2E2.Line := es2_2a ++ (es2_2b ++ es2_2c)

theorem band2_2 : Binary73.F1E6.run (jobs 2 Binary73.F1E7.bs2) = es2_2 := by
  unfold es2_2
  rw [Binary73.F1E6.run_parts,piece2_2a,piece2_2b,piece2_2c]

def es2_3a : List Binary73.F2E2.Line := [(96,[0,3,3,2,3,2,3],[2,3,0,4,0,0,3,0,0,1,0,4,0,0,0,3]),
  (96,[0,2,2,2,3,1,2],[1,2,0,4,1,1,3,0,0,1,0,4,0,0,0,3]),
  (96,[0,3,3,1,2,1,2],[1,2,0,4,0,0,3,0,1,2,0,4,0,0,0,3]),
  (96,[0,2,2,1,2,2,3],[1,2,0,4,0,0,3,0,0,1,0,4,1,1,0,3]),
  (96,[0,1,1,2,3,0,1],[0,1,0,4,2,2,3,0,0,1,0,4,0,0,0,3]),
  (96,[0,2,2,1,2,0,1],[0,1,0,4,1,1,3,0,1,2,0,4,0,0,0,3]),
  (96,[0,1,1,1,2,1,2],[0,1,0,4,1,1,3,0,0,1,0,4,1,1,0,3]),
  (96,[0,3,3,0,1,0,1],[0,1,0,4,0,0,3,0,2,3,0,4,0,0,0,3]),
  (96,[0,2,2,0,1,1,2],[0,1,0,4,0,0,3,0,1,2,0,4,1,1,0,3]),
  (96,[0,1,1,0,1,2,3],[0,1,0,4,0,0,3,0,0,1,0,4,2,2,0,3])]

theorem piece2_3a : Binary73.F1E6.run ((jobs 2 Binary73.F1E7.bs3).take 400) = es2_3a := by decide +kernel

def es2_3b : List Binary73.F2E2.Line := []

theorem piece2_3b : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs3).drop 400).take 400) = es2_3b := by decide +kernel

def es2_3c : List Binary73.F2E2.Line := [(116,[3,1,3,2,3,2,0],[2,2,0,3,0,4,0,1,3,0,0,0,0,1,0,4]),
  (116,[2,0,3,2,2,1,0],[1,1,0,3,0,4,1,2,3,0,0,0,0,1,0,4]),
  (116,[2,1,2,1,3,1,0],[1,1,0,3,0,4,0,1,3,0,1,1,0,1,0,4]),
  (116,[3,0,2,1,2,2,0],[1,1,0,3,0,4,0,1,3,0,0,0,1,2,0,4]),
  (116,[1,0,2,1,2,0,0],[0,0,0,3,0,4,1,2,3,0,1,1,0,1,0,4]),
  (116,[1,1,1,0,3,0,0],[0,0,0,3,0,4,0,1,3,0,2,2,0,1,0,4]),
  (116,[2,0,1,0,2,1,0],[0,0,0,3,0,4,0,1,3,0,1,1,1,2,0,4]),
  (120,[3,1,1,2,3,3,1],[0,4,0,4,2,2,0,0,0,1,0,1,3,0,0,3]),
  (120,[2,1,2,2,2,3,2],[0,4,0,4,1,1,1,1,0,1,0,1,3,0,0,3]),
  (120,[3,2,2,1,2,3,1],[0,4,0,4,1,1,0,0,1,2,0,1,3,0,0,3]),
  (120,[2,2,1,1,3,3,2],[0,4,0,4,1,1,0,0,0,1,1,2,3,0,0,3]),
  (120,[1,1,3,2,1,3,3],[0,4,0,4,0,0,2,2,0,1,0,1,3,0,0,3]),
  (120,[2,2,3,1,1,3,2],[0,4,0,4,0,0,1,1,1,2,0,1,3,0,0,3]),
  (120,[1,2,2,1,2,3,3],[0,4,0,4,0,0,1,1,0,1,1,2,3,0,0,3]),
  (120,[3,3,3,0,1,3,1],[0,4,0,4,0,0,0,0,2,3,0,1,3,0,0,3]),
  (120,[2,3,2,0,2,3,2],[0,4,0,4,0,0,0,0,1,2,1,2,3,0,0,3]),
  (120,[1,3,1,0,3,3,3],[0,4,0,4,0,0,0,0,0,1,2,3,3,0,0,3])]

theorem piece2_3c : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs3).drop 400).drop 400) = es2_3c := by decide +kernel

def es2_3 : List Binary73.F2E2.Line := es2_3a ++ (es2_3b ++ es2_3c)

theorem band2_3 : Binary73.F1E6.run (jobs 2 Binary73.F1E7.bs3) = es2_3 := by
  unfold es2_3
  rw [Binary73.F1E6.run_parts,piece2_3a,piece2_3b,piece2_3c]

def es2b : List Binary73.F2E2.Line := [es2_2,es2_3].flatten

#check Binary73.E6T2.es2_2a
#check Binary73.E6T2.piece2_2a
#check Binary73.E6T2.es2_2b
#check Binary73.E6T2.piece2_2b
#check Binary73.E6T2.es2_2c
#check Binary73.E6T2.piece2_2c
#check Binary73.E6T2.es2_2
#check Binary73.E6T2.band2_2
#check Binary73.E6T2.es2_3a
#check Binary73.E6T2.piece2_3a
#check Binary73.E6T2.es2_3b
#check Binary73.E6T2.piece2_3b
#check Binary73.E6T2.es2_3c
#check Binary73.E6T2.piece2_3c
#check Binary73.E6T2.es2_3
#check Binary73.E6T2.band2_3
#check Binary73.E6T2.es2b

#print axioms Binary73.E6T2.es2_2a
#print axioms Binary73.E6T2.piece2_2a
#print axioms Binary73.E6T2.es2_2b
#print axioms Binary73.E6T2.piece2_2b
#print axioms Binary73.E6T2.es2_2c
#print axioms Binary73.E6T2.piece2_2c
#print axioms Binary73.E6T2.es2_2
#print axioms Binary73.E6T2.band2_2
#print axioms Binary73.E6T2.es2_3a
#print axioms Binary73.E6T2.piece2_3a
#print axioms Binary73.E6T2.es2_3b
#print axioms Binary73.E6T2.piece2_3b
#print axioms Binary73.E6T2.es2_3c
#print axioms Binary73.E6T2.piece2_3c
#print axioms Binary73.E6T2.es2_3
#print axioms Binary73.E6T2.band2_3
#print axioms Binary73.E6T2.es2b

end Binary73.E6T2

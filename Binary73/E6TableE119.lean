import Binary73.F1Bands117
import Binary73.E6Bands119
import Binary73.F1Tables113
import Binary73.F2Rows101

namespace Binary73.E6T2
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def es2_0a : List Binary73.F2E2.Line := [(0,[3,3,0,1,2,0,1],[2,0,0,4,2,2,0,0,0,4,0,4,1,1,0,0]),
  (0,[2,3,1,1,3,0,0],[2,0,0,4,2,2,0,0,0,4,0,4,0,0,1,1]),
  (0,[2,3,1,1,1,0,2],[2,0,0,4,1,1,1,1,0,4,0,4,1,1,0,0]),
  (0,[1,3,2,1,2,0,1],[2,0,0,4,1,1,1,1,0,4,0,4,0,0,1,1]),
  (0,[3,3,0,0,1,1,2],[2,0,0,4,1,1,0,0,0,4,0,4,2,2,0,0]),
  (0,[2,3,1,0,2,1,1],[2,0,0,4,1,1,0,0,0,4,0,4,1,1,1,1]),
  (0,[1,3,2,0,3,1,0],[2,0,0,4,1,1,0,0,0,4,0,4,0,0,2,2]),
  (0,[1,3,2,1,0,0,3],[2,0,0,4,0,0,2,2,0,4,0,4,1,1,0,0]),
  (0,[0,3,3,1,1,0,2],[2,0,0,4,0,0,2,2,0,4,0,4,0,0,1,1]),
  (0,[2,3,1,0,0,1,3],[2,0,0,4,0,0,1,1,0,4,0,4,2,2,0,0]),
  (0,[1,3,2,0,1,1,2],[2,0,0,4,0,0,1,1,0,4,0,4,1,1,1,1]),
  (0,[0,3,3,0,2,1,1],[2,0,0,4,0,0,1,1,0,4,0,4,0,0,2,2]),
  (12,[1,1,4,2,1,2,1],[3,0,2,2,0,1,0,4,0,3,0,0,0,1,0,4]),
  (12,[2,0,4,2,2,1,1],[3,0,1,1,1,2,0,4,0,3,0,0,0,1,0,4]),
  (12,[1,1,4,1,2,1,2],[3,0,1,1,0,1,0,4,0,3,1,1,0,1,0,4]),
  (12,[2,0,4,1,1,2,2],[3,0,1,1,0,1,0,4,0,3,0,0,1,2,0,4]),
  (12,[2,0,4,1,3,0,2],[3,0,0,0,1,2,0,4,0,3,1,1,0,1,0,4]),
  (12,[1,1,4,0,3,0,3],[3,0,0,0,0,1,0,4,0,3,2,2,0,1,0,4]),
  (12,[2,0,4,0,2,1,3],[3,0,0,0,0,1,0,4,0,3,1,1,1,2,0,4]),
  (20,[3,1,3,3,1,0,1],[3,0,0,3,0,4,0,4,2,2,0,0,0,1,0,1]),
  (20,[2,1,2,3,2,0,2],[3,0,0,3,0,4,0,4,1,1,1,1,0,1,0,1]),
  (20,[3,0,2,3,1,1,2],[3,0,0,3,0,4,0,4,1,1,0,0,1,2,0,1]),
  (20,[2,0,3,3,2,1,1],[3,0,0,3,0,4,0,4,1,1,0,0,0,1,1,2]),
  (20,[1,1,1,3,3,0,3],[3,0,0,3,0,4,0,4,0,0,2,2,0,1,0,1]),
  (20,[2,0,1,3,2,1,3],[3,0,0,3,0,4,0,4,0,0,1,1,1,2,0,1]),
  (20,[1,0,2,3,3,1,2],[3,0,0,3,0,4,0,4,0,0,1,1,0,1,1,2]),
  (24,[3,3,3,2,0,2,3],[2,3,0,4,0,0,0,3,0,4,0,1,3,0,0,0]),
  (24,[3,2,2,2,0,1,2],[1,2,0,4,1,1,0,3,0,4,0,1,3,0,0,0]),
  (24,[2,3,2,1,0,1,3],[1,2,0,4,0,0,0,3,0,4,1,2,3,0,0,0]),
  (24,[2,2,3,1,0,2,2],[1,2,0,4,0,0,0,3,0,4,0,1,3,0,1,1]),
  (24,[3,1,1,2,0,0,1],[0,1,0,4,2,2,0,3,0,4,0,1,3,0,0,0]),
  (24,[2,2,1,1,0,0,2],[0,1,0,4,1,1,0,3,0,4,1,2,3,0,0,0]),
  (24,[2,1,2,1,0,1,1],[0,1,0,4,1,1,0,3,0,4,0,1,3,0,1,1]),
  (24,[1,3,1,0,0,0,3],[0,1,0,4,0,0,0,3,0,4,2,3,3,0,0,0]),
  (24,[1,2,2,0,0,1,2],[0,1,0,4,0,0,0,3,0,4,1,2,3,0,1,1]),
  (24,[1,1,3,0,0,2,1],[0,1,0,4,0,0,0,3,0,4,0,1,3,0,2,2])]

theorem piece2_0a : Binary73.F1E6.run ((jobs 2 Binary73.F1E7.bs0).take 400) = es2_0a := by decide +kernel

def es2_0b : List Binary73.F2E2.Line := []

theorem piece2_0b : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs0).drop 400).take 400) = es2_0b := by decide +kernel

def es2_0c : List Binary73.F2E2.Line := []

theorem piece2_0c : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs0).drop 400).drop 400) = es2_0c := by decide +kernel

def es2_0 : List Binary73.F2E2.Line := es2_0a ++ (es2_0b ++ es2_0c)

theorem band2_0 : Binary73.F1E6.run (jobs 2 Binary73.F1E7.bs0) = es2_0 := by
  unfold es2_0
  rw [Binary73.F1E6.run_parts,piece2_0a,piece2_0b,piece2_0c]

def es2_1a : List Binary73.F2E2.Line := [(36,[1,1,1,2,4,2,1],[3,0,2,2,0,4,0,1,0,0,0,3,0,1,0,4]),
  (36,[1,0,2,2,4,1,2],[3,0,1,1,0,4,1,2,0,0,0,3,0,1,0,4]),
  (36,[2,1,2,1,4,1,1],[3,0,1,1,0,4,0,1,1,1,0,3,0,1,0,4]),
  (36,[2,0,1,1,4,2,2],[3,0,1,1,0,4,0,1,0,0,0,3,1,2,0,4]),
  (36,[2,0,3,1,4,0,2],[3,0,0,0,0,4,1,2,1,1,0,3,0,1,0,4]),
  (36,[3,1,3,0,4,0,1],[3,0,0,0,0,4,0,1,2,2,0,3,0,1,0,4]),
  (36,[3,0,2,0,4,1,2],[3,0,0,0,0,4,0,1,1,1,0,3,1,2,0,4]),
  (48,[3,3,0,2,3,2,3],[2,3,0,4,0,3,0,0,0,1,0,4,3,0,0,0]),
  (48,[2,2,0,2,2,1,3],[1,2,0,4,0,3,1,1,0,1,0,4,3,0,0,0]),
  (48,[3,3,0,1,2,1,2],[1,2,0,4,0,3,0,0,1,2,0,4,3,0,0,0]),
  (48,[2,2,0,1,3,2,2],[1,2,0,4,0,3,0,0,0,1,0,4,3,0,1,1]),
  (48,[1,1,0,2,1,0,3],[0,1,0,4,0,3,2,2,0,1,0,4,3,0,0,0]),
  (48,[2,2,0,1,1,0,2],[0,1,0,4,0,3,1,1,1,2,0,4,3,0,0,0]),
  (48,[1,1,0,1,2,1,2],[0,1,0,4,0,3,1,1,0,1,0,4,3,0,1,1]),
  (48,[3,3,0,0,1,0,1],[0,1,0,4,0,3,0,0,2,3,0,4,3,0,0,0]),
  (48,[2,2,0,0,2,1,1],[0,1,0,4,0,3,0,0,1,2,0,4,3,0,1,1]),
  (48,[1,1,0,0,3,2,1],[0,1,0,4,0,3,0,0,0,1,0,4,3,0,2,2])]

theorem piece2_1a : Binary73.F1E6.run ((jobs 2 Binary73.F1E7.bs1).take 400) = es2_1a := by decide +kernel

def es2_1b : List Binary73.F2E2.Line := []

theorem piece2_1b : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs1).drop 400).take 400) = es2_1b := by decide +kernel

def es2_1c : List Binary73.F2E2.Line := []

theorem piece2_1c : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs1).drop 400).drop 400) = es2_1c := by decide +kernel

def es2_1 : List Binary73.F2E2.Line := es2_1a ++ (es2_1b ++ es2_1c)

theorem band2_1 : Binary73.F1E6.run (jobs 2 Binary73.F1E7.bs1) = es2_1 := by
  unfold es2_1
  rw [Binary73.F1E6.run_parts,piece2_1a,piece2_1b,piece2_1c]

def es2a : List Binary73.F2E2.Line := [es2_0,es2_1].flatten

#check Binary73.E6T2.es2_0a
#check Binary73.E6T2.piece2_0a
#check Binary73.E6T2.es2_0b
#check Binary73.E6T2.piece2_0b
#check Binary73.E6T2.es2_0c
#check Binary73.E6T2.piece2_0c
#check Binary73.E6T2.es2_0
#check Binary73.E6T2.band2_0
#check Binary73.E6T2.es2_1a
#check Binary73.E6T2.piece2_1a
#check Binary73.E6T2.es2_1b
#check Binary73.E6T2.piece2_1b
#check Binary73.E6T2.es2_1c
#check Binary73.E6T2.piece2_1c
#check Binary73.E6T2.es2_1
#check Binary73.E6T2.band2_1
#check Binary73.E6T2.es2a

#print axioms Binary73.E6T2.es2_0a
#print axioms Binary73.E6T2.piece2_0a
#print axioms Binary73.E6T2.es2_0b
#print axioms Binary73.E6T2.piece2_0b
#print axioms Binary73.E6T2.es2_0c
#print axioms Binary73.E6T2.piece2_0c
#print axioms Binary73.E6T2.es2_0
#print axioms Binary73.E6T2.band2_0
#print axioms Binary73.E6T2.es2_1a
#print axioms Binary73.E6T2.piece2_1a
#print axioms Binary73.E6T2.es2_1b
#print axioms Binary73.E6T2.piece2_1b
#print axioms Binary73.E6T2.es2_1c
#print axioms Binary73.E6T2.piece2_1c
#print axioms Binary73.E6T2.es2_1
#print axioms Binary73.E6T2.band2_1
#print axioms Binary73.E6T2.es2a

end Binary73.E6T2

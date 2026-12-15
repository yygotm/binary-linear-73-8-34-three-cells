import Binary73.F1Bands117
import Binary73.E6Bands119
import Binary73.F1Tables113
import Binary73.F2Rows101

namespace Binary73.E6T2
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def es1_0a : List Binary73.F2E2.Line := [(0,[4,2,0,2,0,2,0],[2,0,3,3,0,4,0,0,0,4,0,0,0,4,0,0]),
  (0,[4,1,1,2,0,1,1],[2,0,2,2,0,4,1,1,0,4,0,0,0,4,0,0]),
  (0,[4,2,0,1,1,1,1],[2,0,2,2,0,4,0,0,0,4,1,1,0,4,0,0]),
  (0,[4,1,1,1,1,2,0],[2,0,2,2,0,4,0,0,0,4,0,0,0,4,1,1]),
  (0,[4,0,2,2,0,0,2],[2,0,1,1,0,4,2,2,0,4,0,0,0,4,0,0]),
  (0,[4,1,1,1,1,0,2],[2,0,1,1,0,4,1,1,0,4,1,1,0,4,0,0]),
  (0,[4,0,2,1,1,1,1],[2,0,1,1,0,4,1,1,0,4,0,0,0,4,1,1]),
  (0,[4,2,0,0,2,0,2],[2,0,1,1,0,4,0,0,0,4,2,2,0,4,0,0]),
  (0,[4,1,1,0,2,1,1],[2,0,1,1,0,4,0,0,0,4,1,1,0,4,1,1]),
  (0,[4,0,2,0,2,2,0],[2,0,1,1,0,4,0,0,0,4,0,0,0,4,2,2]),
  (0,[4,0,2,0,2,0,2],[2,0,0,0,0,4,1,1,0,4,1,1,0,4,1,1])]

theorem piece1_0a : Binary73.F1E6.run ((jobs 1 Binary73.F1E7.bs0).take 400) = es1_0a := by decide +kernel

def es1_0b : List Binary73.F2E2.Line := []

theorem piece1_0b : Binary73.F1E6.run (((jobs 1 Binary73.F1E7.bs0).drop 400).take 400) = es1_0b := by decide +kernel

def es1_0c : List Binary73.F2E2.Line := [(20,[4,2,3,2,3,2,0],[2,3,0,3,0,4,0,0,0,4,0,0,0,1,3,0]),
  (20,[3,1,3,2,2,1,0],[1,2,0,3,0,4,1,1,0,4,0,0,0,1,3,0]),
  (20,[3,2,2,1,3,1,0],[1,2,0,3,0,4,0,0,0,4,1,1,0,1,3,0]),
  (20,[4,1,2,1,2,2,0],[1,2,0,3,0,4,0,0,0,4,0,0,1,2,3,0]),
  (20,[2,0,3,2,1,0,0],[0,1,0,3,0,4,2,2,0,4,0,0,0,1,3,0]),
  (20,[2,1,2,1,2,0,0],[0,1,0,3,0,4,1,1,0,4,1,1,0,1,3,0]),
  (20,[3,0,2,1,1,1,0],[0,1,0,3,0,4,1,1,0,4,0,0,1,2,3,0]),
  (20,[2,2,1,0,3,0,0],[0,1,0,3,0,4,0,0,0,4,2,2,0,1,3,0]),
  (20,[3,1,1,0,2,1,0],[0,1,0,3,0,4,0,0,0,4,1,1,1,2,3,0]),
  (20,[4,0,1,0,1,2,0],[0,1,0,3,0,4,0,0,0,4,0,0,2,3,3,0])]

theorem piece1_0c : Binary73.F1E6.run (((jobs 1 Binary73.F1E7.bs0).drop 400).drop 400) = es1_0c := by decide +kernel

def es1_0 : List Binary73.F2E2.Line := es1_0a ++ (es1_0b ++ es1_0c)

theorem band1_0 : Binary73.F1E6.run (jobs 1 Binary73.F1E7.bs0) = es1_0 := by
  unfold es1_0
  rw [Binary73.F1E6.run_parts,piece1_0a,piece1_0b,piece1_0c]

def es1_1a : List Binary73.F2E2.Line := [(40,[4,2,3,2,3,2,0],[2,3,3,0,0,4,0,0,0,4,0,0,0,1,0,3]),
  (40,[3,1,3,2,2,1,0],[1,2,3,0,0,4,1,1,0,4,0,0,0,1,0,3]),
  (40,[3,2,2,1,3,1,0],[1,2,3,0,0,4,0,0,0,4,1,1,0,1,0,3]),
  (40,[4,1,2,1,2,2,0],[1,2,3,0,0,4,0,0,0,4,0,0,1,2,0,3]),
  (40,[2,0,3,2,1,0,0],[0,1,3,0,0,4,2,2,0,4,0,0,0,1,0,3]),
  (40,[2,1,2,1,2,0,0],[0,1,3,0,0,4,1,1,0,4,1,1,0,1,0,3]),
  (40,[3,0,2,1,1,1,0],[0,1,3,0,0,4,1,1,0,4,0,0,1,2,0,3]),
  (40,[2,2,1,0,3,0,0],[0,1,3,0,0,4,0,0,0,4,2,2,0,1,0,3]),
  (40,[3,1,1,0,2,1,0],[0,1,3,0,0,4,0,0,0,4,1,1,1,2,0,3]),
  (40,[4,0,1,0,1,2,0],[0,1,3,0,0,4,0,0,0,4,0,0,2,3,0,3])]

theorem piece1_1a : Binary73.F1E6.run ((jobs 1 Binary73.F1E7.bs1).take 400) = es1_1a := by decide +kernel

def es1_1b : List Binary73.F2E2.Line := []

theorem piece1_1b : Binary73.F1E6.run (((jobs 1 Binary73.F1E7.bs1).drop 400).take 400) = es1_1b := by decide +kernel

def es1_1c : List Binary73.F2E2.Line := [(60,[4,3,1,3,1,2,0],[0,4,3,3,0,4,0,0,0,4,0,0,2,0,0,0]),
  (60,[4,2,2,3,1,1,1],[0,4,2,2,0,4,1,1,0,4,0,0,2,0,0,0]),
  (60,[4,3,1,2,2,1,1],[0,4,2,2,0,4,0,0,0,4,1,1,2,0,0,0]),
  (60,[4,2,2,2,2,2,0],[0,4,2,2,0,4,0,0,0,4,0,0,2,0,1,1]),
  (60,[4,1,3,3,1,0,2],[0,4,1,1,0,4,2,2,0,4,0,0,2,0,0,0]),
  (60,[4,2,2,2,2,0,2],[0,4,1,1,0,4,1,1,0,4,1,1,2,0,0,0]),
  (60,[4,1,3,2,2,1,1],[0,4,1,1,0,4,1,1,0,4,0,0,2,0,1,1]),
  (60,[4,3,1,1,3,0,2],[0,4,1,1,0,4,0,0,0,4,2,2,2,0,0,0]),
  (60,[4,2,2,1,3,1,1],[0,4,1,1,0,4,0,0,0,4,1,1,2,0,1,1]),
  (60,[4,1,3,1,3,2,0],[0,4,1,1,0,4,0,0,0,4,0,0,2,0,2,2]),
  (60,[4,0,4,2,2,0,2],[0,4,0,0,0,4,2,2,0,4,0,0,2,0,1,1]),
  (60,[4,1,3,1,3,0,2],[0,4,0,0,0,4,1,1,0,4,1,1,2,0,1,1]),
  (60,[4,0,4,1,3,1,1],[0,4,0,0,0,4,1,1,0,4,0,0,2,0,2,2]),
  (60,[4,2,2,0,4,0,2],[0,4,0,0,0,4,0,0,0,4,2,2,2,0,1,1]),
  (60,[4,1,3,0,4,1,1],[0,4,0,0,0,4,0,0,0,4,1,1,2,0,2,2]),
  (60,[4,0,4,0,4,2,0],[0,4,0,0,0,4,0,0,0,4,0,0,2,0,3,3])]

theorem piece1_1c : Binary73.F1E6.run (((jobs 1 Binary73.F1E7.bs1).drop 400).drop 400) = es1_1c := by decide +kernel

def es1_1 : List Binary73.F2E2.Line := es1_1a ++ (es1_1b ++ es1_1c)

theorem band1_1 : Binary73.F1E6.run (jobs 1 Binary73.F1E7.bs1) = es1_1 := by
  unfold es1_1
  rw [Binary73.F1E6.run_parts,piece1_1a,piece1_1b,piece1_1c]

def es1a : List Binary73.F2E2.Line := [es1_0,es1_1].flatten

#check Binary73.E6T2.es1_0a
#check Binary73.E6T2.piece1_0a
#check Binary73.E6T2.es1_0b
#check Binary73.E6T2.piece1_0b
#check Binary73.E6T2.es1_0c
#check Binary73.E6T2.piece1_0c
#check Binary73.E6T2.es1_0
#check Binary73.E6T2.band1_0
#check Binary73.E6T2.es1_1a
#check Binary73.E6T2.piece1_1a
#check Binary73.E6T2.es1_1b
#check Binary73.E6T2.piece1_1b
#check Binary73.E6T2.es1_1c
#check Binary73.E6T2.piece1_1c
#check Binary73.E6T2.es1_1
#check Binary73.E6T2.band1_1
#check Binary73.E6T2.es1a

#print axioms Binary73.E6T2.es1_0a
#print axioms Binary73.E6T2.piece1_0a
#print axioms Binary73.E6T2.es1_0b
#print axioms Binary73.E6T2.piece1_0b
#print axioms Binary73.E6T2.es1_0c
#print axioms Binary73.E6T2.piece1_0c
#print axioms Binary73.E6T2.es1_0
#print axioms Binary73.E6T2.band1_0
#print axioms Binary73.E6T2.es1_1a
#print axioms Binary73.E6T2.piece1_1a
#print axioms Binary73.E6T2.es1_1b
#print axioms Binary73.E6T2.piece1_1b
#print axioms Binary73.E6T2.es1_1c
#print axioms Binary73.E6T2.piece1_1c
#print axioms Binary73.E6T2.es1_1
#print axioms Binary73.E6T2.band1_1
#print axioms Binary73.E6T2.es1a

end Binary73.E6T2

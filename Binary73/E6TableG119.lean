import Binary73.F1Bands117
import Binary73.E6Bands119
import Binary73.F1Tables113
import Binary73.F2Rows101

namespace Binary73.E6T2
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def es2_4a : List Binary73.F2E2.Line := [(132,[1,1,1,2,1,2,4],[3,0,2,2,0,1,0,4,0,0,0,3,0,4,0,1]),
  (132,[2,0,1,2,2,1,4],[3,0,1,1,1,2,0,4,0,0,0,3,0,4,0,1]),
  (132,[2,1,2,1,1,1,4],[3,0,1,1,0,1,0,4,1,1,0,3,0,4,0,1]),
  (132,[1,0,2,1,2,2,4],[3,0,1,1,0,1,0,4,0,0,0,3,0,4,1,2]),
  (132,[3,0,2,1,2,0,4],[3,0,0,0,1,2,0,4,1,1,0,3,0,4,0,1]),
  (132,[3,1,3,0,1,0,4],[3,0,0,0,0,1,0,4,2,2,0,3,0,4,0,1]),
  (132,[2,0,3,0,2,1,4],[3,0,0,0,0,1,0,4,1,1,0,3,0,4,1,2]),
  (144,[0,3,3,2,3,2,3],[2,3,0,4,0,0,0,3,0,1,0,4,0,0,3,0]),
  (144,[0,2,2,2,3,1,2],[1,2,0,4,1,1,0,3,0,1,0,4,0,0,3,0]),
  (144,[0,3,3,1,2,1,2],[1,2,0,4,0,0,0,3,1,2,0,4,0,0,3,0]),
  (144,[0,2,2,1,2,2,3],[1,2,0,4,0,0,0,3,0,1,0,4,1,1,3,0]),
  (144,[0,1,1,2,3,0,1],[0,1,0,4,2,2,0,3,0,1,0,4,0,0,3,0]),
  (144,[0,2,2,1,2,0,1],[0,1,0,4,1,1,0,3,1,2,0,4,0,0,3,0]),
  (144,[0,1,1,1,2,1,2],[0,1,0,4,1,1,0,3,0,1,0,4,1,1,3,0]),
  (144,[0,3,3,0,1,0,1],[0,1,0,4,0,0,0,3,2,3,0,4,0,0,3,0]),
  (144,[0,2,2,0,1,1,2],[0,1,0,4,0,0,0,3,1,2,0,4,1,1,3,0]),
  (144,[0,1,1,0,1,2,3],[0,1,0,4,0,0,0,3,0,1,0,4,2,2,3,0])]

theorem piece2_4a : Binary73.F1E6.run ((jobs 2 Binary73.F1E7.bs4).take 400) = es2_4a := by decide +kernel

def es2_4b : List Binary73.F2E2.Line := []

theorem piece2_4b : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs4).drop 400).take 400) = es2_4b := by decide +kernel

def es2_4c : List Binary73.F2E2.Line := []

theorem piece2_4c : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs4).drop 400).drop 400) = es2_4c := by decide +kernel

def es2_4 : List Binary73.F2E2.Line := es2_4a ++ (es2_4b ++ es2_4c)

theorem band2_4 : Binary73.F1E6.run (jobs 2 Binary73.F1E7.bs4) = es2_4 := by
  unfold es2_4
  rw [Binary73.F1E6.run_parts,piece2_4a,piece2_4b,piece2_4c]

def es2_5a : List Binary73.F2E2.Line := []

theorem piece2_5a : Binary73.F1E6.run ((jobs 2 Binary73.F1E7.bs5).take 400) = es2_5a := by decide +kernel

def es2_5b : List Binary73.F2E2.Line := [(172,[0,1,3,2,3,2,3],[2,2,3,0,0,1,0,4,0,0,0,3,0,1,0,4]),
  (172,[0,0,2,2,3,1,2],[1,1,3,0,1,2,0,4,0,0,0,3,0,1,0,4]),
  (172,[0,1,3,1,2,1,2],[1,1,3,0,0,1,0,4,1,1,0,3,0,1,0,4]),
  (172,[0,0,2,1,2,2,3],[1,1,3,0,0,1,0,4,0,0,0,3,1,2,0,4])]

theorem piece2_5b : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs5).drop 400).take 400) = es2_5b := by decide +kernel

def es2_5c : List Binary73.F2E2.Line := [(172,[0,0,2,1,2,0,1],[0,0,3,0,1,2,0,4,1,1,0,3,0,1,0,4]),
  (172,[0,1,3,0,1,0,1],[0,0,3,0,0,1,0,4,2,2,0,3,0,1,0,4]),
  (172,[0,0,2,0,1,1,2],[0,0,3,0,0,1,0,4,1,1,0,3,1,2,0,4]),
  (184,[1,3,1,2,1,2,4],[0,4,2,3,0,0,0,3,0,1,0,4,3,0,0,0]),
  (184,[2,2,1,2,2,1,4],[0,4,1,2,1,1,0,3,0,1,0,4,3,0,0,0]),
  (184,[2,3,2,1,1,1,4],[0,4,1,2,0,0,0,3,1,2,0,4,3,0,0,0]),
  (184,[1,2,2,1,2,2,4],[0,4,1,2,0,0,0,3,0,1,0,4,3,0,1,1]),
  (184,[3,1,1,2,3,0,4],[0,4,0,1,2,2,0,3,0,1,0,4,3,0,0,0]),
  (184,[3,2,2,1,2,0,4],[0,4,0,1,1,1,0,3,1,2,0,4,3,0,0,0]),
  (184,[2,1,2,1,3,1,4],[0,4,0,1,1,1,0,3,0,1,0,4,3,0,1,1]),
  (184,[3,3,3,0,1,0,4],[0,4,0,1,0,0,0,3,2,3,0,4,3,0,0,0]),
  (184,[2,2,3,0,2,1,4],[0,4,0,1,0,0,0,3,1,2,0,4,3,0,1,1]),
  (184,[1,1,3,0,3,2,4],[0,4,0,1,0,0,0,3,0,1,0,4,3,0,2,2])]

theorem piece2_5c : Binary73.F1E6.run (((jobs 2 Binary73.F1E7.bs5).drop 400).drop 400) = es2_5c := by decide +kernel

def es2_5 : List Binary73.F2E2.Line := es2_5a ++ (es2_5b ++ es2_5c)

theorem band2_5 : Binary73.F1E6.run (jobs 2 Binary73.F1E7.bs5) = es2_5 := by
  unfold es2_5
  rw [Binary73.F1E6.run_parts,piece2_5a,piece2_5b,piece2_5c]

def es2c : List Binary73.F2E2.Line := [es2_4,es2_5].flatten

#check Binary73.E6T2.es2_4a
#check Binary73.E6T2.piece2_4a
#check Binary73.E6T2.es2_4b
#check Binary73.E6T2.piece2_4b
#check Binary73.E6T2.es2_4c
#check Binary73.E6T2.piece2_4c
#check Binary73.E6T2.es2_4
#check Binary73.E6T2.band2_4
#check Binary73.E6T2.es2_5a
#check Binary73.E6T2.piece2_5a
#check Binary73.E6T2.es2_5b
#check Binary73.E6T2.piece2_5b
#check Binary73.E6T2.es2_5c
#check Binary73.E6T2.piece2_5c
#check Binary73.E6T2.es2_5
#check Binary73.E6T2.band2_5
#check Binary73.E6T2.es2c

#print axioms Binary73.E6T2.es2_4a
#print axioms Binary73.E6T2.piece2_4a
#print axioms Binary73.E6T2.es2_4b
#print axioms Binary73.E6T2.piece2_4b
#print axioms Binary73.E6T2.es2_4c
#print axioms Binary73.E6T2.piece2_4c
#print axioms Binary73.E6T2.es2_4
#print axioms Binary73.E6T2.band2_4
#print axioms Binary73.E6T2.es2_5a
#print axioms Binary73.E6T2.piece2_5a
#print axioms Binary73.E6T2.es2_5b
#print axioms Binary73.E6T2.piece2_5b
#print axioms Binary73.E6T2.es2_5c
#print axioms Binary73.E6T2.piece2_5c
#print axioms Binary73.E6T2.es2_5
#print axioms Binary73.E6T2.band2_5
#print axioms Binary73.E6T2.es2c

end Binary73.E6T2

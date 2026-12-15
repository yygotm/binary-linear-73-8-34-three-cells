import Binary73.F1Check114
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F3Cut96
import Binary73.F4Frame89

namespace Binary73.F1E3
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- i is an offset in e+U and j is an offset in f+U, in the selected chart. -/
def test (q : Binary73.F2E2.Key) (i j : Fin 16) (s : Fin 7) : Bool :=
  if s = 0 ∨ s = 4 then
    Binary73.F3T2.fails (Binary73.F2E2.boxFor q) (1,j)
      (Binary73.F4T1.weightAt 1 q.1.2.2 j) s
  else
    Binary73.F3T2.fails (Binary73.F2E2.boxFor q) (2,i)
      (Binary73.F4T1.weightAt 2 q.2.1.2.2 i) s

#check Binary73.F1E3.test

#print axioms Binary73.F1E3.test

end Binary73.F1E3

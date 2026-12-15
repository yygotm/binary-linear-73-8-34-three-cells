import Binary73.F2Rows101
import Binary73.F2Check101

namespace Binary73.E6T2
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def q348 : Binary73.F2E2.Key := ((240,[1,2,3,0,3,2,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,2,2]),(0,[2,3,1,0,2,1,1],[2,0,0,4,1,1,0,0,0,4,0,4,1,1,1,1]),240)
def q349 : Binary73.F2E2.Key := ((240,[1,2,3,0,3,2,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,2,2]),(240,[2,3,1,2,2,1,3],[0,4,0,4,1,1,1,1,2,0,0,4,1,1,0,0]),0)
def q350 : Binary73.F2E2.Key := ((240,[1,2,3,0,3,2,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,2,2]),(240,[2,3,1,2,2,1,3],[0,4,0,4,1,1,1,1,2,0,0,4,1,1,0,0]),240)
def block42 : List Binary73.F2E2.Key := [q348,q349,q350]

#check Binary73.E6T2.q348
#check Binary73.E6T2.q349
#check Binary73.E6T2.q350
#check Binary73.E6T2.block42

#print axioms Binary73.E6T2.q348
#print axioms Binary73.E6T2.q349
#print axioms Binary73.E6T2.q350
#print axioms Binary73.E6T2.block42

end Binary73.E6T2

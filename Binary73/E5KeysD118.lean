import Binary73.F2Check101
import Binary73.F2Rows101

namespace Binary73.E5T3
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def q70 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,3,1],[1,1,1,1,0,2,0,0,0,0,0,0,0,0,1,1]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),0)
def q71 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,3,1],[1,1,1,1,0,2,0,0,0,0,0,0,0,0,1,1]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),0)
def q73 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,3,1],[1,1,1,1,0,2,0,0,0,0,0,0,0,0,1,1]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),204)
def q74 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,3,1],[1,1,1,1,0,2,0,0,0,0,0,0,0,0,1,1]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),204)
def block15 : List Binary73.F2E2.Key := [q70,q71,q73,q74]

def q96 : Binary73.F2E2.Key := ((240,[3,3,2,3,2,2,1],[1,1,1,1,1,1,0,0,0,2,0,0,0,0,0,0]),(0,[0,1,1,2,0,1,1],[0,0,0,6,0,2,1,3,0,2,0,2,2,0,2,0]),0)
def q97 : Binary73.F2E2.Key := ((240,[3,3,2,3,2,2,1],[1,1,1,1,1,1,0,0,0,2,0,0,0,0,0,0]),(0,[1,1,0,2,1,1,0],[0,0,0,6,1,3,0,2,0,2,0,2,2,0,2,0]),0)
def q99 : Binary73.F2E2.Key := ((240,[3,3,2,3,2,2,1],[1,1,1,1,1,1,0,0,0,2,0,0,0,0,0,0]),(0,[0,1,1,2,0,1,1],[0,0,0,6,0,2,1,3,0,2,0,2,2,0,2,0]),240)
def q100 : Binary73.F2E2.Key := ((240,[3,3,2,3,2,2,1],[1,1,1,1,1,1,0,0,0,2,0,0,0,0,0,0]),(0,[1,1,0,2,1,1,0],[0,0,0,6,1,3,0,2,0,2,0,2,2,0,2,0]),240)
def block16 : List Binary73.F2E2.Key := [q96,q97,q99,q100]

def q102 : Binary73.F2E2.Key := ((240,[2,3,3,3,1,2,2],[1,1,1,1,0,0,1,1,0,2,0,0,0,0,0,0]),(0,[0,1,1,2,0,1,1],[0,0,0,6,0,2,1,3,0,2,0,2,2,0,2,0]),0)
def q103 : Binary73.F2E2.Key := ((240,[2,3,3,3,1,2,2],[1,1,1,1,0,0,1,1,0,2,0,0,0,0,0,0]),(0,[1,1,0,2,1,1,0],[0,0,0,6,1,3,0,2,0,2,0,2,2,0,2,0]),0)
def q105 : Binary73.F2E2.Key := ((240,[2,3,3,3,1,2,2],[1,1,1,1,0,0,1,1,0,2,0,0,0,0,0,0]),(0,[0,1,1,2,0,1,1],[0,0,0,6,0,2,1,3,0,2,0,2,2,0,2,0]),240)
def q106 : Binary73.F2E2.Key := ((240,[2,3,3,3,1,2,2],[1,1,1,1,0,0,1,1,0,2,0,0,0,0,0,0]),(0,[1,1,0,2,1,1,0],[0,0,0,6,1,3,0,2,0,2,0,2,2,0,2,0]),240)
def block17 : List Binary73.F2E2.Key := [q102,q103,q105,q106]

def q108 : Binary73.F2E2.Key := ((240,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,0,2,0,0,1,1,0,0]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),0)
def q109 : Binary73.F2E2.Key := ((240,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,0,2,0,0,1,1,0,0]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),0)
def q111 : Binary73.F2E2.Key := ((240,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,0,2,0,0,1,1,0,0]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),240)
def q112 : Binary73.F2E2.Key := ((240,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,0,2,0,0,1,1,0,0]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),240)
def block18 : List Binary73.F2E2.Key := [q108,q109,q111,q112]

def q114 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,3,1],[1,1,1,1,0,0,0,0,0,2,0,0,0,0,1,1]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),0)
def q115 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,3,1],[1,1,1,1,0,0,0,0,0,2,0,0,0,0,1,1]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),0)
def q117 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,3,1],[1,1,1,1,0,0,0,0,0,2,0,0,0,0,1,1]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),240)
def q118 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,3,1],[1,1,1,1,0,0,0,0,0,2,0,0,0,0,1,1]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),240)
def block19 : List Binary73.F2E2.Key := [q114,q115,q117,q118]

#check Binary73.E5T3.q70
#check Binary73.E5T3.q71
#check Binary73.E5T3.q73
#check Binary73.E5T3.q74
#check Binary73.E5T3.block15
#check Binary73.E5T3.q96
#check Binary73.E5T3.q97
#check Binary73.E5T3.q99
#check Binary73.E5T3.q100
#check Binary73.E5T3.block16
#check Binary73.E5T3.q102
#check Binary73.E5T3.q103
#check Binary73.E5T3.q105
#check Binary73.E5T3.q106
#check Binary73.E5T3.block17
#check Binary73.E5T3.q108
#check Binary73.E5T3.q109
#check Binary73.E5T3.q111
#check Binary73.E5T3.q112
#check Binary73.E5T3.block18
#check Binary73.E5T3.q114
#check Binary73.E5T3.q115
#check Binary73.E5T3.q117
#check Binary73.E5T3.q118
#check Binary73.E5T3.block19

#print axioms Binary73.E5T3.q70
#print axioms Binary73.E5T3.q71
#print axioms Binary73.E5T3.q73
#print axioms Binary73.E5T3.q74
#print axioms Binary73.E5T3.block15
#print axioms Binary73.E5T3.q96
#print axioms Binary73.E5T3.q97
#print axioms Binary73.E5T3.q99
#print axioms Binary73.E5T3.q100
#print axioms Binary73.E5T3.block16
#print axioms Binary73.E5T3.q102
#print axioms Binary73.E5T3.q103
#print axioms Binary73.E5T3.q105
#print axioms Binary73.E5T3.q106
#print axioms Binary73.E5T3.block17
#print axioms Binary73.E5T3.q108
#print axioms Binary73.E5T3.q109
#print axioms Binary73.E5T3.q111
#print axioms Binary73.E5T3.q112
#print axioms Binary73.E5T3.block18
#print axioms Binary73.E5T3.q114
#print axioms Binary73.E5T3.q115
#print axioms Binary73.E5T3.q117
#print axioms Binary73.E5T3.q118
#print axioms Binary73.E5T3.block19

end Binary73.E5T3

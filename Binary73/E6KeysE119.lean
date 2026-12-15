import Binary73.F2Rows101
import Binary73.F2Check101

namespace Binary73.E6T2
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def q6 : Binary73.F2E2.Key := ((0,[1,2,3,3,2,1,4],[0,2,0,0,0,0,2,2,0,0,1,1,0,0,0,0]),(0,[2,3,1,1,1,0,2],[2,0,0,4,1,1,1,1,0,4,0,4,1,1,0,0]),0)
def q7 : Binary73.F2E2.Key := ((0,[4,2,2,1,1,3,3],[0,2,0,0,0,0,0,0,1,1,0,0,2,2,0,0]),(0,[2,3,1,0,2,1,1],[2,0,0,4,1,1,0,0,0,4,0,4,1,1,1,1]),0)
def q8 : Binary73.F2E2.Key := ((0,[2,2,4,1,3,3,1],[0,2,0,0,0,0,0,0,1,1,0,0,0,0,2,2]),(0,[1,3,2,0,1,1,2],[2,0,0,4,0,0,1,1,0,4,0,4,1,1,1,1]),0)
def block28 : List Binary73.F2E2.Key := [q6,q7,q8]

def q9 : Binary73.F2E2.Key := ((0,[3,2,1,1,2,3,4],[0,2,0,0,0,0,0,0,0,0,1,1,2,2,0,0]),(0,[1,3,2,0,1,1,2],[2,0,0,4,0,0,1,1,0,4,0,4,1,1,1,1]),0)
def q10 : Binary73.F2E2.Key := ((0,[1,2,3,1,4,3,2],[0,2,0,0,0,0,0,0,0,0,1,1,0,0,2,2]),(0,[2,3,1,0,2,1,1],[2,0,0,4,1,1,0,0,0,4,0,4,1,1,1,1]),0)
def q79 : Binary73.F2E2.Key := ((60,[2,1,3,2,2,3,3],[1,1,0,0,0,0,1,1,0,0,0,0,0,2,1,1]),(0,[4,0,2,1,1,1,1],[2,0,1,1,0,4,1,1,0,4,0,0,0,4,1,1]),0)
def block29 : List Binary73.F2E2.Key := [q9,q10,q79]

def q80 : Binary73.F2E2.Key := ((60,[2,1,3,2,2,3,3],[1,1,0,0,0,0,1,1,0,0,0,0,0,2,1,1]),(0,[4,0,2,1,1,1,1],[2,0,1,1,0,4,1,1,0,4,0,0,0,4,1,1]),60)
def q81 : Binary73.F2E2.Key := ((60,[2,1,3,2,2,3,3],[1,1,0,0,0,0,1,1,0,0,0,0,0,2,1,1]),(60,[4,2,2,1,3,1,1],[0,4,1,1,0,4,0,0,0,4,1,1,2,0,1,1]),0)
def q82 : Binary73.F2E2.Key := ((60,[2,1,3,2,2,3,3],[1,1,0,0,0,0,1,1,0,0,0,0,0,2,1,1]),(60,[4,2,2,1,3,1,1],[0,4,1,1,0,4,0,0,0,4,1,1,2,0,1,1]),60)
def block30 : List Binary73.F2E2.Key := [q80,q81,q82]

def q95 : Binary73.F2E2.Key := ((60,[2,2,2,1,3,3,3],[1,1,0,0,0,0,0,0,0,0,1,1,0,2,1,1]),(0,[4,1,1,0,2,1,1],[2,0,1,1,0,4,0,0,0,4,1,1,0,4,1,1]),0)
def q96 : Binary73.F2E2.Key := ((60,[2,2,2,1,3,3,3],[1,1,0,0,0,0,0,0,0,0,1,1,0,2,1,1]),(0,[4,1,1,0,2,1,1],[2,0,1,1,0,4,0,0,0,4,1,1,0,4,1,1]),60)
def q97 : Binary73.F2E2.Key := ((60,[2,2,2,1,3,3,3],[1,1,0,0,0,0,0,0,0,0,1,1,0,2,1,1]),(60,[4,1,3,2,2,1,1],[0,4,1,1,0,4,1,1,0,4,0,0,2,0,1,1]),0)
def block31 : List Binary73.F2E2.Key := [q95,q96,q97]

def q98 : Binary73.F2E2.Key := ((60,[2,2,2,1,3,3,3],[1,1,0,0,0,0,0,0,0,0,1,1,0,2,1,1]),(60,[4,1,3,2,2,1,1],[0,4,1,1,0,4,1,1,0,4,0,0,2,0,1,1]),60)
def q175 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,1,3],[1,1,0,0,0,2,1,1,0,0,1,1,0,0,0,0]),(0,[4,1,1,1,1,0,2],[2,0,1,1,0,4,1,1,0,4,1,1,0,4,0,0]),0)
def q176 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,1,3],[1,1,0,0,0,2,1,1,0,0,1,1,0,0,0,0]),(0,[4,1,1,1,1,0,2],[2,0,1,1,0,4,1,1,0,4,1,1,0,4,0,0]),204)
def block32 : List Binary73.F2E2.Key := [q98,q175,q176]

def q177 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,1,3],[1,1,0,0,0,2,1,1,0,0,1,1,0,0,0,0]),(204,[4,1,3,1,1,2,2],[0,4,1,1,2,0,1,1,0,4,0,0,0,4,1,1]),0)
def q178 : Binary73.F2E2.Key := ((204,[2,2,2,3,3,1,3],[1,1,0,0,0,2,1,1,0,0,1,1,0,0,0,0]),(204,[4,1,3,1,1,2,2],[0,4,1,1,2,0,1,1,0,4,0,0,0,4,1,1]),204)
def q179 : Binary73.F2E2.Key := ((204,[2,1,3,3,3,2,2],[1,1,0,0,0,2,1,1,0,0,0,0,0,0,1,1]),(0,[4,0,2,1,1,1,1],[2,0,1,1,0,4,1,1,0,4,0,0,0,4,1,1]),0)
def block33 : List Binary73.F2E2.Key := [q177,q178,q179]

def q180 : Binary73.F2E2.Key := ((204,[2,1,3,3,3,2,2],[1,1,0,0,0,2,1,1,0,0,0,0,0,0,1,1]),(0,[4,0,2,1,1,1,1],[2,0,1,1,0,4,1,1,0,4,0,0,0,4,1,1]),204)
def q181 : Binary73.F2E2.Key := ((204,[2,1,3,3,3,2,2],[1,1,0,0,0,2,1,1,0,0,0,0,0,0,1,1]),(204,[4,2,2,1,1,1,3],[0,4,1,1,2,0,1,1,0,4,1,1,0,4,0,0]),0)
def q182 : Binary73.F2E2.Key := ((204,[2,1,3,3,3,2,2],[1,1,0,0,0,2,1,1,0,0,0,0,0,0,1,1]),(204,[4,2,2,1,1,1,3],[0,4,1,1,2,0,1,1,0,4,1,1,0,4,0,0]),204)
def block34 : List Binary73.F2E2.Key := [q180,q181,q182]

#check Binary73.E6T2.q6
#check Binary73.E6T2.q7
#check Binary73.E6T2.q8
#check Binary73.E6T2.block28
#check Binary73.E6T2.q9
#check Binary73.E6T2.q10
#check Binary73.E6T2.q79
#check Binary73.E6T2.block29
#check Binary73.E6T2.q80
#check Binary73.E6T2.q81
#check Binary73.E6T2.q82
#check Binary73.E6T2.block30
#check Binary73.E6T2.q95
#check Binary73.E6T2.q96
#check Binary73.E6T2.q97
#check Binary73.E6T2.block31
#check Binary73.E6T2.q98
#check Binary73.E6T2.q175
#check Binary73.E6T2.q176
#check Binary73.E6T2.block32
#check Binary73.E6T2.q177
#check Binary73.E6T2.q178
#check Binary73.E6T2.q179
#check Binary73.E6T2.block33
#check Binary73.E6T2.q180
#check Binary73.E6T2.q181
#check Binary73.E6T2.q182
#check Binary73.E6T2.block34

#print axioms Binary73.E6T2.q6
#print axioms Binary73.E6T2.q7
#print axioms Binary73.E6T2.q8
#print axioms Binary73.E6T2.block28
#print axioms Binary73.E6T2.q9
#print axioms Binary73.E6T2.q10
#print axioms Binary73.E6T2.q79
#print axioms Binary73.E6T2.block29
#print axioms Binary73.E6T2.q80
#print axioms Binary73.E6T2.q81
#print axioms Binary73.E6T2.q82
#print axioms Binary73.E6T2.block30
#print axioms Binary73.E6T2.q95
#print axioms Binary73.E6T2.q96
#print axioms Binary73.E6T2.q97
#print axioms Binary73.E6T2.block31
#print axioms Binary73.E6T2.q98
#print axioms Binary73.E6T2.q175
#print axioms Binary73.E6T2.q176
#print axioms Binary73.E6T2.block32
#print axioms Binary73.E6T2.q177
#print axioms Binary73.E6T2.q178
#print axioms Binary73.E6T2.q179
#print axioms Binary73.E6T2.block33
#print axioms Binary73.E6T2.q180
#print axioms Binary73.E6T2.q181
#print axioms Binary73.E6T2.q182
#print axioms Binary73.E6T2.block34

end Binary73.E6T2

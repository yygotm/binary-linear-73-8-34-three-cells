import Binary73.F2Check101
import Binary73.F2Rows101

namespace Binary73.E5T3
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def q16 : Binary73.F2E2.Key := ((60,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,1,1,0,0,0,2,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),0)
def q17 : Binary73.F2E2.Key := ((60,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,1,1,0,0,0,2,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),0)
def q19 : Binary73.F2E2.Key := ((60,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,1,1,0,0,0,2,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),60)
def q20 : Binary73.F2E2.Key := ((60,[3,3,2,2,1,3,2],[1,1,1,1,0,0,0,0,1,1,0,0,0,2,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),60)
def block10 : List Binary73.F2E2.Key := [q16,q17,q19,q20]

def q22 : Binary73.F2E2.Key := ((60,[2,3,1,2,2,3,3],[1,1,1,1,0,0,0,0,0,0,1,1,0,2,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),0)
def q23 : Binary73.F2E2.Key := ((60,[2,3,1,2,2,3,3],[1,1,1,1,0,0,0,0,0,0,1,1,0,2,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),0)
def q25 : Binary73.F2E2.Key := ((60,[2,3,1,2,2,3,3],[1,1,1,1,0,0,0,0,0,0,1,1,0,2,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),60)
def q26 : Binary73.F2E2.Key := ((60,[2,3,1,2,2,3,3],[1,1,1,1,0,0,0,0,0,0,1,1,0,2,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),60)
def block11 : List Binary73.F2E2.Key := [q22,q23,q25,q26]

def q52 : Binary73.F2E2.Key := ((204,[3,3,2,3,2,2,1],[1,1,1,1,0,2,0,0,1,1,0,0,0,0,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),0)
def q53 : Binary73.F2E2.Key := ((204,[3,3,2,3,2,2,1],[1,1,1,1,0,2,0,0,1,1,0,0,0,0,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),0)
def q55 : Binary73.F2E2.Key := ((204,[3,3,2,3,2,2,1],[1,1,1,1,0,2,0,0,1,1,0,0,0,0,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),204)
def q56 : Binary73.F2E2.Key := ((204,[3,3,2,3,2,2,1],[1,1,1,1,0,2,0,0,1,1,0,0,0,0,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),204)
def block12 : List Binary73.F2E2.Key := [q52,q53,q55,q56]

def q58 : Binary73.F2E2.Key := ((204,[2,3,1,3,3,2,2],[1,1,1,1,0,2,0,0,0,0,1,1,0,0,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),0)
def q59 : Binary73.F2E2.Key := ((204,[2,3,1,3,3,2,2],[1,1,1,1,0,2,0,0,0,0,1,1,0,0,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),0)
def q61 : Binary73.F2E2.Key := ((204,[2,3,1,3,3,2,2],[1,1,1,1,0,2,0,0,0,0,1,1,0,0,0,0]),(0,[0,2,0,1,1,1,1],[0,0,0,6,0,2,0,2,0,2,1,3,2,0,2,0]),204)
def q62 : Binary73.F2E2.Key := ((204,[2,3,1,3,3,2,2],[1,1,1,1,0,2,0,0,0,0,1,1,0,0,0,0]),(0,[1,2,1,1,0,1,0],[0,0,0,6,0,2,0,2,1,3,0,2,2,0,2,0]),204)
def block13 : List Binary73.F2E2.Key := [q58,q59,q61,q62]

def q64 : Binary73.F2E2.Key := ((204,[3,2,1,3,2,3,2],[1,1,1,1,0,2,0,0,0,0,0,0,1,1,0,0]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),0)
def q65 : Binary73.F2E2.Key := ((204,[3,2,1,3,2,3,2],[1,1,1,1,0,2,0,0,0,0,0,0,1,1,0,0]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),0)
def q67 : Binary73.F2E2.Key := ((204,[3,2,1,3,2,3,2],[1,1,1,1,0,2,0,0,0,0,0,0,1,1,0,0]),(0,[0,1,1,1,1,2,0],[0,0,0,6,0,2,0,2,0,2,0,2,2,0,3,1]),204)
def q68 : Binary73.F2E2.Key := ((204,[3,2,1,3,2,3,2],[1,1,1,1,0,2,0,0,0,0,0,0,1,1,0,0]),(0,[1,1,0,1,0,2,1],[0,0,0,6,0,2,0,2,0,2,0,2,3,1,2,0]),204)
def block14 : List Binary73.F2E2.Key := [q64,q65,q67,q68]

#check Binary73.E5T3.q16
#check Binary73.E5T3.q17
#check Binary73.E5T3.q19
#check Binary73.E5T3.q20
#check Binary73.E5T3.block10
#check Binary73.E5T3.q22
#check Binary73.E5T3.q23
#check Binary73.E5T3.q25
#check Binary73.E5T3.q26
#check Binary73.E5T3.block11
#check Binary73.E5T3.q52
#check Binary73.E5T3.q53
#check Binary73.E5T3.q55
#check Binary73.E5T3.q56
#check Binary73.E5T3.block12
#check Binary73.E5T3.q58
#check Binary73.E5T3.q59
#check Binary73.E5T3.q61
#check Binary73.E5T3.q62
#check Binary73.E5T3.block13
#check Binary73.E5T3.q64
#check Binary73.E5T3.q65
#check Binary73.E5T3.q67
#check Binary73.E5T3.q68
#check Binary73.E5T3.block14

#print axioms Binary73.E5T3.q16
#print axioms Binary73.E5T3.q17
#print axioms Binary73.E5T3.q19
#print axioms Binary73.E5T3.q20
#print axioms Binary73.E5T3.block10
#print axioms Binary73.E5T3.q22
#print axioms Binary73.E5T3.q23
#print axioms Binary73.E5T3.q25
#print axioms Binary73.E5T3.q26
#print axioms Binary73.E5T3.block11
#print axioms Binary73.E5T3.q52
#print axioms Binary73.E5T3.q53
#print axioms Binary73.E5T3.q55
#print axioms Binary73.E5T3.q56
#print axioms Binary73.E5T3.block12
#print axioms Binary73.E5T3.q58
#print axioms Binary73.E5T3.q59
#print axioms Binary73.E5T3.q61
#print axioms Binary73.E5T3.q62
#print axioms Binary73.E5T3.block13
#print axioms Binary73.E5T3.q64
#print axioms Binary73.E5T3.q65
#print axioms Binary73.E5T3.q67
#print axioms Binary73.E5T3.q68
#print axioms Binary73.E5T3.block14

end Binary73.E5T3

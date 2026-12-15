import Binary73.F2Rows101
import Binary73.F2Check101

namespace Binary73.E6T2
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def q271 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,1,3],[1,1,0,0,0,0,1,1,0,2,1,1,0,0,0,0]),(0,[4,1,1,1,1,0,2],[2,0,1,1,0,4,1,1,0,4,1,1,0,4,0,0]),0)
def q272 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,1,3],[1,1,0,0,0,0,1,1,0,2,1,1,0,0,0,0]),(0,[4,1,1,1,1,0,2],[2,0,1,1,0,4,1,1,0,4,1,1,0,4,0,0]),240)
def q273 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,1,3],[1,1,0,0,0,0,1,1,0,2,1,1,0,0,0,0]),(240,[4,1,1,1,3,2,2],[0,4,1,1,0,4,0,0,2,0,1,1,0,4,1,1]),0)
def block35 : List Binary73.F2E2.Key := [q271,q272,q273]

def q274 : Binary73.F2E2.Key := ((240,[2,3,3,2,2,1,3],[1,1,0,0,0,0,1,1,0,2,1,1,0,0,0,0]),(240,[4,1,1,1,3,2,2],[0,4,1,1,0,4,0,0,2,0,1,1,0,4,1,1]),240)
def q291 : Binary73.F2E2.Key := ((240,[2,3,3,1,3,2,2],[1,1,0,0,0,0,0,0,0,2,1,1,0,0,1,1]),(0,[4,1,1,0,2,1,1],[2,0,1,1,0,4,0,0,0,4,1,1,0,4,1,1]),0)
def q292 : Binary73.F2E2.Key := ((240,[2,3,3,1,3,2,2],[1,1,0,0,0,0,0,0,0,2,1,1,0,0,1,1]),(0,[4,1,1,0,2,1,1],[2,0,1,1,0,4,0,0,0,4,1,1,0,4,1,1]),240)
def block36 : List Binary73.F2E2.Key := [q274,q291,q292]

def q293 : Binary73.F2E2.Key := ((240,[2,3,3,1,3,2,2],[1,1,0,0,0,0,0,0,0,2,1,1,0,0,1,1]),(240,[4,1,1,2,2,1,3],[0,4,1,1,0,4,1,1,2,0,1,1,0,4,0,0]),0)
def q294 : Binary73.F2E2.Key := ((240,[2,3,3,1,3,2,2],[1,1,0,0,0,0,0,0,0,2,1,1,0,0,1,1]),(240,[4,1,1,2,2,1,3],[0,4,1,1,0,4,1,1,2,0,1,1,0,4,0,0]),240)
def q323 : Binary73.F2E2.Key := ((240,[3,2,1,2,3,0,1],[0,0,0,0,2,2,0,0,0,2,1,1,0,0,0,0]),(0,[1,3,2,1,2,0,1],[2,0,0,4,1,1,1,1,0,4,0,4,0,0,1,1]),0)
def block37 : List Binary73.F2E2.Key := [q293,q294,q323]

def q324 : Binary73.F2E2.Key := ((240,[3,2,1,2,3,0,1],[0,0,0,0,2,2,0,0,0,2,1,1,0,0,0,0]),(0,[1,3,2,1,2,0,1],[2,0,0,4,1,1,1,1,0,4,0,4,0,0,1,1]),240)
def q325 : Binary73.F2E2.Key := ((240,[3,2,1,2,3,0,1],[0,0,0,0,2,2,0,0,0,2,1,1,0,0,0,0]),(240,[1,3,2,1,2,2,3],[0,4,0,4,0,0,1,1,2,0,0,4,1,1,1,1]),0)
def q326 : Binary73.F2E2.Key := ((240,[3,2,1,2,3,0,1],[0,0,0,0,2,2,0,0,0,2,1,1,0,0,0,0]),(240,[1,3,2,1,2,2,3],[0,4,0,4,0,0,1,1,2,0,0,4,1,1,1,1]),240)
def block38 : List Binary73.F2E2.Key := [q324,q325,q326]

def q331 : Binary73.F2E2.Key := ((240,[1,2,3,2,1,0,3],[0,0,0,0,0,0,2,2,0,2,1,1,0,0,0,0]),(0,[2,3,1,1,1,0,2],[2,0,0,4,1,1,1,1,0,4,0,4,1,1,0,0]),0)
def q332 : Binary73.F2E2.Key := ((240,[1,2,3,2,1,0,3],[0,0,0,0,0,0,2,2,0,2,1,1,0,0,0,0]),(0,[2,3,1,1,1,0,2],[2,0,0,4,1,1,1,1,0,4,0,4,1,1,0,0]),240)
def q333 : Binary73.F2E2.Key := ((240,[1,2,3,2,1,0,3],[0,0,0,0,0,0,2,2,0,2,1,1,0,0,0,0]),(240,[2,3,1,1,3,2,2],[0,4,0,4,1,1,0,0,2,0,0,4,1,1,1,1]),0)
def block39 : List Binary73.F2E2.Key := [q331,q332,q333]

def q334 : Binary73.F2E2.Key := ((240,[1,2,3,2,1,0,3],[0,0,0,0,0,0,2,2,0,2,1,1,0,0,0,0]),(240,[2,3,1,1,3,2,2],[0,4,0,4,1,1,0,0,2,0,0,4,1,1,1,1]),240)
def q343 : Binary73.F2E2.Key := ((240,[3,2,1,0,1,2,3],[0,0,0,0,0,0,0,0,0,2,1,1,2,2,0,0]),(0,[1,3,2,0,1,1,2],[2,0,0,4,0,0,1,1,0,4,0,4,1,1,1,1]),0)
def q344 : Binary73.F2E2.Key := ((240,[3,2,1,0,1,2,3],[0,0,0,0,0,0,0,0,0,2,1,1,2,2,0,0]),(0,[1,3,2,0,1,1,2],[2,0,0,4,0,0,1,1,0,4,0,4,1,1,1,1]),240)
def block40 : List Binary73.F2E2.Key := [q334,q343,q344]

def q345 : Binary73.F2E2.Key := ((240,[3,2,1,0,1,2,3],[0,0,0,0,0,0,0,0,0,2,1,1,2,2,0,0]),(240,[1,3,2,2,3,1,2],[0,4,0,4,1,1,1,1,2,0,0,4,0,0,1,1]),0)
def q346 : Binary73.F2E2.Key := ((240,[3,2,1,0,1,2,3],[0,0,0,0,0,0,0,0,0,2,1,1,2,2,0,0]),(240,[1,3,2,2,3,1,2],[0,4,0,4,1,1,1,1,2,0,0,4,0,0,1,1]),240)
def q347 : Binary73.F2E2.Key := ((240,[1,2,3,0,3,2,1],[0,0,0,0,0,0,0,0,0,2,1,1,0,0,2,2]),(0,[2,3,1,0,2,1,1],[2,0,0,4,1,1,0,0,0,4,0,4,1,1,1,1]),0)
def block41 : List Binary73.F2E2.Key := [q345,q346,q347]

#check Binary73.E6T2.q271
#check Binary73.E6T2.q272
#check Binary73.E6T2.q273
#check Binary73.E6T2.block35
#check Binary73.E6T2.q274
#check Binary73.E6T2.q291
#check Binary73.E6T2.q292
#check Binary73.E6T2.block36
#check Binary73.E6T2.q293
#check Binary73.E6T2.q294
#check Binary73.E6T2.q323
#check Binary73.E6T2.block37
#check Binary73.E6T2.q324
#check Binary73.E6T2.q325
#check Binary73.E6T2.q326
#check Binary73.E6T2.block38
#check Binary73.E6T2.q331
#check Binary73.E6T2.q332
#check Binary73.E6T2.q333
#check Binary73.E6T2.block39
#check Binary73.E6T2.q334
#check Binary73.E6T2.q343
#check Binary73.E6T2.q344
#check Binary73.E6T2.block40
#check Binary73.E6T2.q345
#check Binary73.E6T2.q346
#check Binary73.E6T2.q347
#check Binary73.E6T2.block41

#print axioms Binary73.E6T2.q271
#print axioms Binary73.E6T2.q272
#print axioms Binary73.E6T2.q273
#print axioms Binary73.E6T2.block35
#print axioms Binary73.E6T2.q274
#print axioms Binary73.E6T2.q291
#print axioms Binary73.E6T2.q292
#print axioms Binary73.E6T2.block36
#print axioms Binary73.E6T2.q293
#print axioms Binary73.E6T2.q294
#print axioms Binary73.E6T2.q323
#print axioms Binary73.E6T2.block37
#print axioms Binary73.E6T2.q324
#print axioms Binary73.E6T2.q325
#print axioms Binary73.E6T2.q326
#print axioms Binary73.E6T2.block38
#print axioms Binary73.E6T2.q331
#print axioms Binary73.E6T2.q332
#print axioms Binary73.E6T2.q333
#print axioms Binary73.E6T2.block39
#print axioms Binary73.E6T2.q334
#print axioms Binary73.E6T2.q343
#print axioms Binary73.E6T2.q344
#print axioms Binary73.E6T2.block40
#print axioms Binary73.E6T2.q345
#print axioms Binary73.E6T2.q346
#print axioms Binary73.E6T2.q347
#print axioms Binary73.E6T2.block41

end Binary73.E6T2

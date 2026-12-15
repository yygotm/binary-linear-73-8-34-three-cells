import Binary73.F2Check101
import Binary73.F2Rows101

namespace Binary73.F1E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- Each key records f and e (mask, seven counts and sixteen entries), then C. -/
def key0 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),0)
def key1 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),48)
def key2 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),68)
def key3 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),116)
def key4 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),136)
def key5 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),184)
def key6 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),204)
def key7 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(48,[0,0,4,1,1,0,0],[0,0,0,3,0,2,3,2,0,4,1,0,0,0,5,0]),252)
def key8 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),0)
def key9 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),48)
def key10 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),68)
def key11 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),116)
def key12 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),136)
def key13 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),184)
def key14 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),204)
def key15 : Binary73.F2E2.Key := ((48,[2,2,2,3,3,2,2],[1,1,1,0,2,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,2,0,1,1,2,4],[0,2,3,2,0,0,0,3,0,0,5,0,0,4,1,0]),252)
def key16 : Binary73.F2E2.Key := ((108,[1,3,2,2,2,3,1],[1,0,2,1,0,0,0,0,1,0,1,0,0,0,2,0]),(108,[3,1,0,0,4,1,3],[0,3,1,0,0,4,0,0,1,0,5,0,2,2,0,2]),60)
def key17 : Binary73.F2E2.Key := ((108,[1,3,2,2,2,3,1],[1,0,2,1,0,0,0,0,1,0,1,0,0,0,2,0]),(108,[3,1,0,0,4,1,3],[0,3,1,0,0,4,0,0,1,0,5,0,2,2,0,2]),80)
def key18 : Binary73.F2E2.Key := ((120,[1,2,2,3,2,3,1],[1,0,2,1,1,0,1,0,0,0,0,0,0,0,2,0]),(120,[3,0,4,1,0,1,3],[0,3,1,0,1,0,5,0,0,4,0,0,2,2,0,2]),60)
def key19 : Binary73.F2E2.Key := ((120,[1,2,2,3,2,3,1],[1,0,2,1,1,0,1,0,0,0,0,0,0,0,2,0]),(120,[3,0,4,1,0,1,3],[0,3,1,0,1,0,5,0,0,4,0,0,2,2,0,2]),68)
def key20 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),0)
def key21 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),48)
def key22 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),68)
def key23 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),116)
def key24 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),136)
def key25 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),184)
def key26 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),204)
def key27 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(116,[3,2,0,1,4,2,4],[3,2,0,2,0,3,0,0,0,0,5,0,0,4,1,0]),252)
def key28 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),0)
def key29 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),48)
def key30 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),68)
def key31 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),116)
def key32 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),136)
def key33 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),184)
def key34 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),204)
def key35 : Binary73.F2E2.Key := ((184,[1,2,2,3,2,2,2],[1,0,1,1,1,0,2,0,0,0,1,0,0,0,1,0]),(184,[3,0,4,1,4,0,0],[0,3,0,0,3,2,0,2,0,4,1,0,0,0,5,0]),252)

def survivors : List Binary73.F2E2.Key :=
  [key0,key1,key2,key3,key4,key5,key6,key7,key8,key9,key10,key11,key12,key13,key14,key15,key16,key17,key18,key19,key20,key21,key22,key23,key24,key25,key26,key27,key28,key29,key30,key31,key32,key33,key34,key35]

#check Binary73.F1E4.key0
#check Binary73.F1E4.key1
#check Binary73.F1E4.key2
#check Binary73.F1E4.key3
#check Binary73.F1E4.key4
#check Binary73.F1E4.key5
#check Binary73.F1E4.key6
#check Binary73.F1E4.key7
#check Binary73.F1E4.key8
#check Binary73.F1E4.key9
#check Binary73.F1E4.key10
#check Binary73.F1E4.key11
#check Binary73.F1E4.key12
#check Binary73.F1E4.key13
#check Binary73.F1E4.key14
#check Binary73.F1E4.key15
#check Binary73.F1E4.key16
#check Binary73.F1E4.key17
#check Binary73.F1E4.key18
#check Binary73.F1E4.key19
#check Binary73.F1E4.key20
#check Binary73.F1E4.key21
#check Binary73.F1E4.key22
#check Binary73.F1E4.key23
#check Binary73.F1E4.key24
#check Binary73.F1E4.key25
#check Binary73.F1E4.key26
#check Binary73.F1E4.key27
#check Binary73.F1E4.key28
#check Binary73.F1E4.key29
#check Binary73.F1E4.key30
#check Binary73.F1E4.key31
#check Binary73.F1E4.key32
#check Binary73.F1E4.key33
#check Binary73.F1E4.key34
#check Binary73.F1E4.key35
#check Binary73.F1E4.survivors

#print axioms Binary73.F1E4.key0
#print axioms Binary73.F1E4.key1
#print axioms Binary73.F1E4.key2
#print axioms Binary73.F1E4.key3
#print axioms Binary73.F1E4.key4
#print axioms Binary73.F1E4.key5
#print axioms Binary73.F1E4.key6
#print axioms Binary73.F1E4.key7
#print axioms Binary73.F1E4.key8
#print axioms Binary73.F1E4.key9
#print axioms Binary73.F1E4.key10
#print axioms Binary73.F1E4.key11
#print axioms Binary73.F1E4.key12
#print axioms Binary73.F1E4.key13
#print axioms Binary73.F1E4.key14
#print axioms Binary73.F1E4.key15
#print axioms Binary73.F1E4.key16
#print axioms Binary73.F1E4.key17
#print axioms Binary73.F1E4.key18
#print axioms Binary73.F1E4.key19
#print axioms Binary73.F1E4.key20
#print axioms Binary73.F1E4.key21
#print axioms Binary73.F1E4.key22
#print axioms Binary73.F1E4.key23
#print axioms Binary73.F1E4.key24
#print axioms Binary73.F1E4.key25
#print axioms Binary73.F1E4.key26
#print axioms Binary73.F1E4.key27
#print axioms Binary73.F1E4.key28
#print axioms Binary73.F1E4.key29
#print axioms Binary73.F1E4.key30
#print axioms Binary73.F1E4.key31
#print axioms Binary73.F1E4.key32
#print axioms Binary73.F1E4.key33
#print axioms Binary73.F1E4.key34
#print axioms Binary73.F1E4.key35
#print axioms Binary73.F1E4.survivors

end Binary73.F1E4

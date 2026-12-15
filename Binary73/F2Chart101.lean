import Binary73.F2Chart100

namespace Binary73.F2E2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E1 (atCode Pull Stable recover_index)

/- Each ordered address i<j, k<l uses the unordered F and E pairs.
   Each nibble in the code gives an old point in the new chart. -/
abbrev Recipe := Fin 8 × Fin 8 × Fin 8 × ℕ
def blank : Recipe := (0,0,0,0)

def book : List (List (List (List Recipe))) := [
[[[blank,blank,blank,blank,blank,blank,blank],[blank,blank,blank,blank,blank,blank],[(1,2,3,0xfedcba9876543210),(1,2,4,0xfedcba9876543210),(1,2,5,0xfedcba9876543210),(1,2,4,0x7654fedcba983210),(1,2,5,0x7654ba98fedc3210)],[(1,2,5,0xfedc7654ba983210),(1,2,4,0xefdcab9867542310),(1,2,5,0x7654fedcba983210),(1,2,4,0x6754efdcab982310)],[(1,2,3,0xfedc7654ba983210),(1,2,4,0xba98fedc76543210),(1,2,5,0xba987654fedc3210)],[(1,2,5,0xba98fedc76543210),(1,2,4,0xab98efdc67542310)],[(1,2,3,0xba98fedc76543210)]],
[[blank,blank,blank,blank,blank,blank,blank],[blank,(2,1,3,0xfedcba9876543210),(2,1,4,0xfedcba9876543210),(2,1,5,0xfedcba9876543210),(2,1,4,0xcdefba9845673210),(2,1,5,0x7654ba98fedc3210)],[blank,blank,blank,blank,blank],[(2,1,4,0xdcfeba9854763210),(2,1,5,0x6745ba98efcd3210),(2,1,4,0xefcdba9867453210),(2,1,5,0xefcdba9867453210)],[(2,1,4,0xdcfe98ba76543210),(2,4,6,0xfedcba9876543210),(2,1,4,0xfedc98ba54763210)],[(2,1,4,0xefcd98ba45673210),(2,1,3,0xdcfe98ba76543210)],[(2,1,4,0xcdef98ba67453210)]],
[[blank,blank,blank,blank,blank,blank,blank],[(1,2,3,0xdcfeba9854763210),blank,(1,2,5,0xdcfe5476ba983210),(1,2,4,0x4576cdfeab982310),(1,2,5,0x5476dcfeba983210),(1,2,4,0xcdfeab9845762310)],[blank,(1,2,4,0xdcfeba9854763210),(1,2,5,0x5476ba98dcfe3210),(1,2,4,0x5476dcfeba983210),(1,2,5,0xdcfeba9854763210)],[blank,blank,blank,blank],[(1,2,5,0xba985476dcfe3210),(1,2,4,0xba98dcfe54763210),(1,2,3,0xdcfe5476ba983210)],[(1,2,3,0xba98dcfe54763210),(1,2,4,0xab98cdfe45762310)],[(1,2,5,0xba98dcfe54763210)]],
[[blank,blank,blank,blank,blank,blank,blank],[(2,1,4,0xfedc7654ba983210),(2,1,5,0xfedc7654ba983210),blank,(2,1,3,0xfedc7654ba983210),(2,1,4,0xcdef765489ab3210),(2,1,5,0xba987654fedc3210)],[(2,1,4,0xdcfe5476ba983210),blank,(2,1,4,0xdcfe765498ba3210),(2,4,6,0xfedc7654ba983210),(2,1,4,0xfedc547698ba3210)],[blank,(2,1,5,0xab897654efcd3210),(2,1,4,0xefcd547689ab3210),(2,1,3,0xdcfe5476ba983210)],[blank,blank,blank],[(2,1,4,0xefcd7654ab893210),(2,1,5,0xefcd7654ab893210)],[(2,1,4,0xcdef5476ab893210)]],
[[blank,blank,blank,blank,blank,blank,blank],[(1,2,5,0xdcfe98ba76543210),(1,2,4,0x89bacdfe67542310),(1,2,3,0xdcfe765498ba3210),blank,(1,2,5,0x98badcfe76543210),(1,2,4,0xcdfe89ba67542310)],[(1,2,5,0x765498badcfe3210),(1,2,4,0xdcfe98ba76543210),blank,(1,2,4,0x7654dcfe98ba3210),(1,2,3,0xdcfe98ba76543210)],[(1,2,5,0x98ba7654dcfe3210),blank,(1,2,3,0x98badcfe76543210),(1,2,4,0x6754cdfe89ba2310)],[blank,(1,2,4,0x98badcfe76543210),(1,2,5,0xdcfe765498ba3210)],[blank,blank],[(1,2,5,0x7654dcfe98ba3210)]],
[[blank,blank,blank,blank,blank,blank,blank],[(2,1,4,0x89abfedc45673210),(2,1,5,0x7654fedcba983210),(2,1,4,0xba98fedc76543210),(2,1,5,0xba98fedc76543210),blank,(2,1,3,0xba98fedc76543210)],[(2,1,4,0x89abdcfe67453210),(2,4,6,0xba98fedc76543210),(2,1,4,0xab89dcfe45673210),blank,(2,1,4,0xab89fedc67453210)],[(2,1,4,0xba98dcfe54763210),(2,1,3,0x98badcfe76543210),blank,(2,1,5,0xab89fedc67453210)],[(2,1,4,0x98badcfe76543210),blank,(2,1,4,0x98bafedc54763210)],[blank,(2,1,5,0x6745fedcab893210)],[blank]],
[[blank,blank,blank,blank,blank,blank,blank],[(1,2,5,0x547698bafedc3210),(1,2,4,0x89baefdc45762310),(1,2,5,0x98ba5476fedc3210),(1,2,4,0x4576efdc89ba2310),(1,2,3,0x98bafedc54763210),blank],[(1,2,5,0xfedc98ba54763210),(1,2,4,0xfedc98ba54763210),(1,2,3,0xfedc98ba54763210),(1,2,4,0x5476fedc98ba3210),blank],[(1,2,3,0xfedc547698ba3210),(1,2,4,0xefdc89ba45762310),(1,2,5,0x98bafedc54763210),blank],[(1,2,5,0xfedc547698ba3210),(1,2,4,0x98bafedc54763210),blank],[(1,2,5,0x5476fedc98ba3210),blank],[blank]]],
[[[blank,blank,(1,2,3,0xcdefba9845673210),(1,2,4,0x4567cdefba983210),(1,2,5,0xcdefba9845673210),(1,2,4,0xcdefba9845673210),(1,2,5,0x4567ba98cdef3210)],[blank,blank,blank,blank,blank,blank],[blank,blank,blank,blank,blank],[(1,2,5,0x4567cdefba983210),(1,2,4,0xdcefab9854672310),(1,2,5,0xcdef4567ba983210),(1,2,4,0x5467dcefab982310)],[(1,2,5,0xba98cdef45673210),(1,2,4,0xba98cdef45673210),(1,2,3,0xba98cdef45673210)],[(1,2,3,0xcdef4567ba983210),(1,2,4,0xab98dcef54672310)],[(1,2,5,0xba984567cdef3210)]],
[[blank,(2,1,3,0xefdcab9867542310),blank,(2,1,5,0xefdcab9867542310),(2,1,4,0xefdcab9867542310),(2,1,5,0x6754ab98efdc2310),(2,1,4,0xcdfeab9845762310)],[blank,blank,blank,blank,blank,blank],[blank,(2,1,5,0x7645ab98fecd2310),(2,1,4,0xdcefab9854672310),(2,1,5,0xfecdab9876452310),(2,1,4,0xfecdab9876452310)],[blank,blank,blank,blank],[(2,1,4,0xdcef98ab67542310),(2,1,3,0xdcef98ab67542310),(2,1,4,0xfecd98ab45762310)],[(2,1,4,0xefdc98ab54672310),(2,4,6,0xefdcab9867542310)],[(2,1,4,0xcdfe98ab76452310)]],
[[blank,(1,2,4,0x89abcdef76543210),(1,2,5,0xcdef765489ab3210),blank,(1,2,3,0xcdef765489ab3210),(1,2,4,0xcdef89ab76543210),(1,2,5,0x89ab7654cdef3210)],[blank,blank,blank,blank,blank,blank],[(1,2,5,0x7654cdef89ab3210),blank,(1,2,5,0x89abcdef76543210),(1,2,4,0x7654cdef89ab3210),(1,2,3,0x89abcdef76543210)],[blank,(1,2,4,0xdcef98ab67542310),(1,2,3,0xcdef89ab76543210),(1,2,4,0x6754dcef98ab2310)],[blank,blank,blank],[(1,2,5,0xcdef89ab76543210),(1,2,4,0x98abdcef67542310)],[(1,2,5,0x765489abcdef3210)]],
[[blank,(2,1,5,0xefdc6754ab982310),(2,1,4,0xefdc6754ab982310),(2,1,3,0xefdc6754ab982310),blank,(2,1,5,0xab986754efdc2310),(2,1,4,0xcdfe675489ba2310)],[blank,blank,blank,blank,blank,blank],[(2,1,4,0xdcef5467ab982310),(2,1,5,0xba896754fecd2310),blank,(2,1,3,0xdcef5467ab982310),(2,1,4,0xfecd546789ba2310)],[(2,1,4,0xdcef675498ab2310),blank,(2,1,4,0xefdc546798ab2310),(2,4,6,0xefdc6754ab982310)],[blank,(2,1,5,0xfecd6754ba892310),(2,1,4,0xfecd6754ba892310)],[blank,blank],[(2,1,4,0xcdfe5467ba892310)]],
[[blank,(1,2,4,0x89abfedc45673210),(1,2,5,0x4567fedc89ab3210),(1,2,4,0x4567fedc89ab3210),(1,2,5,0x89abfedc45673210),blank,(1,2,3,0x89abfedc45673210)],[blank,blank,blank,blank,blank,blank],[(1,2,5,0xfedc456789ab3210),(1,2,4,0xfedc89ab45673210),(1,2,3,0xfedc456789ab3210),blank,(1,2,5,0x89ab4567fedc3210)],[(1,2,3,0xfedc89ab45673210),(1,2,4,0xefdc98ab54672310),blank,(1,2,4,0x5467efdc98ab2310)],[(1,2,5,0xfedc89ab45673210),blank,(1,2,5,0x456789abfedc3210)],[blank,(1,2,4,0x98abefdc54672310)],[blank]],
[[blank,(2,1,5,0x6754efdcab982310),(2,1,4,0x89baefdc45762310),(2,1,5,0xab98efdc67542310),(2,1,4,0xab98efdc67542310),(2,1,3,0xab98efdc67542310),blank],[blank,blank,blank,blank,blank,blank],[(2,1,4,0x89badcef76452310),(2,1,3,0x98abdcef67542310),(2,1,4,0xab98dcef54672310),(2,1,5,0xba89efdc76452310),blank],[(2,1,4,0xba89dcef45762310),(2,4,6,0xab98efdc67542310),(2,1,4,0xba89efdc76452310),blank],[(2,1,4,0x98abdcef67542310),(2,1,5,0x7645efdcba892310),blank],[(2,1,4,0x98abefdc54672310),blank],[blank]]],
[[[(1,2,3,0xefcdba9867453210),blank,blank,(1,2,4,0x6745efcdba983210),(1,2,5,0x6745ba98efcd3210),(1,2,4,0xefcdba9867453210),(1,2,5,0xefcdba9867453210)],[blank,blank,(1,2,5,0x6745efcdba983210),(1,2,4,0x7645fecdab982310),(1,2,5,0xefcd6745ba983210),(1,2,4,0xfecdab9876452310)],[blank,blank,blank,blank,blank],[blank,blank,blank,blank],[(1,2,3,0xba98efcd67453210),(1,2,4,0xba98efcd67453210),(1,2,5,0xba98efcd67453210)],[(1,2,5,0xba986745efcd3210),(1,2,4,0xab98fecd76452310)],[(1,2,3,0xefcd6745ba983210)]],
[[(2,1,4,0x89abcdef76543210),blank,(2,1,4,0x89abefcd54763210),blank,(2,1,4,0xab89efcd76543210),(2,4,6,0xab89efcd76543210),(2,1,4,0xab89cdef54763210)],[blank,(2,1,5,0x6745efcdba983210),blank,(2,1,5,0xab89efcd76543210),(2,1,4,0xba98cdef45673210),(2,1,3,0x89abcdef76543210)],[blank,blank,blank,blank,blank],[blank,(2,1,3,0xab89efcd76543210),(2,1,4,0xba98efcd67453210),(2,1,5,0xba98efcd67453210)],[blank,blank,blank],[(2,1,4,0x98baefcd45673210),(2,1,5,0x7654efcdab893210)],[(2,1,4,0x98bacdef67453210)]],
[[(1,2,5,0xefcd98ba45673210),blank,(1,2,5,0x456798baefcd3210),(1,2,4,0x4567efcd98ba3210),blank,(1,2,4,0xefcd98ba45673210),(1,2,3,0xefcd98ba45673210)],[blank,(1,2,4,0x89bafecd54672310),(1,2,5,0x98baefcd45673210),blank,(1,2,3,0xefcd456798ba3210),(1,2,4,0xfecd89ba54672310)],[blank,blank,blank,blank,blank],[(1,2,3,0x98baefcd45673210),blank,(1,2,5,0x98ba4567efcd3210),(1,2,4,0x5467fecd89ba2310)],[blank,(1,2,4,0x98baefcd45673210),(1,2,5,0x4567efcd98ba3210)],[blank,blank],[(1,2,5,0xefcd456798ba3210)]],
[[(2,1,4,0xcdef4567ba983210),blank,(2,1,4,0xefcd6745ba983210),(2,4,6,0xefcd6745ba983210),(2,1,4,0xefcd456798ba3210),blank,(2,1,4,0xcdef674598ba3210)],[blank,(2,1,5,0xefcd6745ba983210),(2,1,4,0xfedc456789ab3210),(2,1,3,0xcdef4567ba983210),blank,(2,1,5,0xab896745fedc3210)],[blank,blank,blank,blank,blank],[(2,1,4,0xdcfe674589ab3210),(2,1,5,0xba986745efcd3210),blank,(2,1,3,0xefcd6745ba983210)],[(2,1,4,0xdcfe4567ab893210),blank,(2,1,4,0xfedc6745ab893210)],[blank,(2,1,5,0xfedc6745ab893210)],[blank]],
[[(1,2,5,0x674598bacdef3210),blank,(1,2,5,0xcdef98ba67453210),(1,2,4,0x6745cdef98ba3210),(1,2,3,0xcdef98ba67453210),(1,2,4,0xcdef98ba67453210),blank],[blank,(1,2,4,0x89badcef76452310),(1,2,3,0x98bacdef67453210),(1,2,4,0x7645dcef89ba2310),(1,2,5,0x98ba6745cdef3210),blank],[blank,blank,blank,blank,blank],[(1,2,5,0x98bacdef67453210),(1,2,4,0xdcef89ba76452310),(1,2,3,0xcdef674598ba3210),blank],[(1,2,5,0x6745cdef98ba3210),(1,2,4,0x98bacdef67453210),blank],[(1,2,5,0xcdef674598ba3210),blank],[blank]]],
[[[(1,2,5,0xefcd547689ab3210),(1,2,4,0x89abefcd54763210),blank,blank,(1,2,5,0x89ab5476efcd3210),(1,2,4,0xefcd89ab54763210),(1,2,3,0xefcd547689ab3210)],[(1,2,5,0x5476efcd89ab3210),blank,blank,(1,2,4,0x4576fecd98ab2310),(1,2,3,0xefcd89ab54763210),(1,2,4,0xfecd98ab45762310)],[blank,blank,(1,2,3,0x89abefcd54763210),(1,2,4,0x5476efcd89ab3210),(1,2,5,0x89abefcd54763210)],[blank,blank,blank,blank],[blank,blank,blank],[(1,2,5,0x547689abefcd3210),(1,2,4,0x98abfecd45762310)],[(1,2,5,0xefcd89ab54763210)]],
[[(2,1,4,0x89bacdfe67542310),(2,1,5,0x7645fecdab982310),blank,(2,1,5,0xba89fecd67542310),blank,(2,1,3,0x89bacdfe67542310),(2,1,4,0xab98cdfe45762310)],[(2,1,4,0x89bafecd54672310),blank,(2,1,4,0xba89fecd67542310),blank,(2,1,4,0xba89cdfe54672310),(2,4,6,0xba89fecd67542310)],[blank,(2,1,3,0xba89fecd67542310),blank,(2,1,5,0xab98fecd76452310),(2,1,4,0xab98fecd76452310)],[blank,blank,blank,blank],[blank,(2,1,5,0x6754fecdba892310),(2,1,4,0x98abfecd45762310)],[blank,blank],[(2,1,4,0x98abcdfe76452310)]],
[[(1,2,5,0x6745dcfe89ab3210),(1,2,4,0x89abdcfe67453210),blank,(1,2,4,0x6745dcfe89ab3210),(1,2,3,0x89abdcfe67453210),blank,(1,2,5,0x89abdcfe67453210)],[(1,2,5,0xdcfe674589ab3210),blank,(1,2,3,0xdcfe89ab67453210),(1,2,4,0x7645cdfe98ab2310),blank,(1,2,4,0xcdfe98ab76452310)],[blank,(1,2,4,0xdcfe89ab67453210),(1,2,5,0x89ab6745dcfe3210),blank,(1,2,3,0xdcfe674589ab3210)],[blank,blank,blank,blank],[(1,2,5,0x674589abdcfe3210),blank,(1,2,5,0xdcfe89ab67453210)],[blank,(1,2,4,0x98abcdfe76452310)],[blank]],
[[(2,1,4,0xcdfe4576ab982310),(2,1,5,0xfecd7645ab982310),blank,(2,1,3,0xcdfe4576ab982310),(2,1,4,0xefdc457689ba2310),(2,1,5,0xba897645efdc2310),blank],[(2,1,4,0xfecd7645ab982310),blank,(2,1,4,0xfecd457698ab2310),(2,4,6,0xfecd7645ab982310),(2,1,4,0xcdfe764598ab2310),blank],[blank,(2,1,5,0xab987645fecd2310),(2,1,4,0xdcef764589ba2310),(2,1,3,0xfecd7645ab982310),blank],[blank,blank,blank,blank],[(2,1,4,0xdcef4576ba892310),(2,1,5,0xefdc7645ba892310),blank],[(2,1,4,0xefdc7645ba892310),blank],[blank]]],
[[[(1,2,3,0xefcd7654ab893210),(1,2,4,0xab89efcd76543210),(1,2,5,0xab897654efcd3210),blank,blank,(1,2,4,0xefcdab8976543210),(1,2,5,0xefcd7654ab893210)],[(1,2,5,0xab89efcd76543210),(1,2,4,0xba89fecd67542310),blank,blank,(1,2,5,0xefcdab8976543210),(1,2,4,0xfecdba8967542310)],[(1,2,3,0xab89efcd76543210),blank,blank,(1,2,4,0x7654efcdab893210),(1,2,5,0x7654efcdab893210)],[blank,blank,(1,2,5,0x7654ab89efcd3210),(1,2,4,0x6754fecdba892310)],[blank,blank,blank],[blank,blank],[(1,2,3,0xefcdab8976543210)]],
[[(2,1,4,0xcdef89ab76543210),(2,4,6,0xefcdab8976543210),(2,1,4,0xefcd89ab54763210),blank,(2,1,4,0xefcdab8976543210),blank,(2,1,4,0xcdefab8954763210)],[(2,1,4,0xfedc89ab45673210),(2,1,3,0xcdef89ab76543210),blank,(2,1,5,0xefcdab8976543210),blank,(2,1,5,0x6745ab89fedc3210)],[(2,1,4,0xdcfe89ab67453210),blank,(2,1,4,0xdcfeab8945673210),blank,(2,1,4,0xfedcab8967453210)],[blank,(2,1,5,0x7654ab89efcd3210),blank,(2,1,5,0xfedcab8967453210)],[blank,blank,blank],[blank,(2,1,3,0xefcdab8976543210)],[blank]],
[[(1,2,5,0xab895476cdef3210),(1,2,4,0xab89cdef54763210),(1,2,3,0xcdef5476ab893210),blank,(1,2,5,0xcdef5476ab893210),(1,2,4,0xcdefab8954763210),blank],[(1,2,3,0xab89cdef54763210),(1,2,4,0xba89dcef45762310),blank,(1,2,4,0x4576dcefba892310),(1,2,5,0x5476ab89cdef3210),blank],[(1,2,5,0xab89cdef54763210),blank,(1,2,5,0x5476cdefab893210),(1,2,4,0x5476cdefab893210),blank],[blank,(1,2,4,0xdcefba8945762310),(1,2,5,0xcdefab8954763210),blank],[blank,blank,blank],[(1,2,3,0xcdefab8954763210),blank],[blank]]],
[[[(1,2,5,0xab89dcfe45673210),(1,2,4,0xab89dcfe45673210),(1,2,3,0xab89dcfe45673210),(1,2,4,0x4567dcfeab893210),blank,blank,(1,2,5,0x4567dcfeab893210)],[(1,2,3,0xdcfe4567ab893210),(1,2,4,0xba89cdfe54672310),(1,2,5,0xdcfeab8945673210),blank,blank,(1,2,4,0xcdfeba8954672310)],[(1,2,5,0xab894567dcfe3210),(1,2,4,0xdcfeab8945673210),blank,blank,(1,2,5,0xdcfe4567ab893210)],[(1,2,5,0x4567ab89dcfe3210),blank,blank,(1,2,4,0x5467cdfeba892310)],[blank,blank,(1,2,3,0xdcfeab8945673210)],[blank,blank],[blank]],
[[(2,1,4,0xcdfe89ba67542310),(2,1,3,0xcdfe89ba67542310),(2,1,4,0xefdc89ba45762310),(2,1,5,0xfecdba8967542310),blank,(2,1,5,0x7645ba89efdc2310),blank],[(2,1,4,0xfecd89ba54672310),(2,4,6,0xfecdba8967542310),(2,1,4,0xfecdba8967542310),blank,(2,1,4,0xcdfeba8954672310),blank],[(2,1,4,0xdcef89ba76452310),(2,1,5,0x6754ba89fecd2310),blank,(2,1,5,0xefdcba8976452310),blank],[(2,1,4,0xdcefba8945762310),blank,(2,1,4,0xefdcba8976452310),blank],[blank,(2,1,3,0xfecdba8967542310),blank],[blank,blank],[blank]]],
[[[(1,2,3,0xab89fedc67453210),(1,2,4,0xab89fedc67453210),(1,2,5,0xab89fedc67453210),(1,2,4,0x6745fedcab893210),(1,2,5,0x6745fedcab893210),blank,blank],[(1,2,5,0xab896745fedc3210),(1,2,4,0xba89efdc76452310),(1,2,5,0x6745ab89fedc3210),(1,2,4,0x7645efdcba892310),blank,blank],[(1,2,3,0xfedc6745ab893210),(1,2,4,0xfedcab8967453210),(1,2,5,0xfedc6745ab893210),blank,blank],[(1,2,5,0xfedcab8967453210),(1,2,4,0xefdcba8976452310),blank,blank],[(1,2,3,0xfedcab8967453210),blank,blank],[blank,blank],[blank]]]]

def pick (i j k l : Fin 8) : Recipe :=
  let row := (book[i.val]?).getD []
  let col := (row[j.val - i.val - 1]?).getD []
  let e := (col[k.val]?).getD []
  (e[l.val - k.val - 1]?).getD blank

abbrev Shape (r s h : Fin 8) : Prop :=
  (r = 1 ∧ s = 2 ∧ h = 3) ∨
  (r = 1 ∧ s = 2 ∧ h = 4) ∨
  (r = 1 ∧ s = 2 ∧ h = 5) ∨
  (r = 2 ∧ s = 1 ∧ h = 3) ∨
  (r = 2 ∧ s = 1 ∧ h = 4) ∨
  (r = 2 ∧ s = 1 ∧ h = 5) ∨
  (r = 2 ∧ s = 4 ∧ h = 6)

abbrev Law (i j k l : Fin 8) (c : Recipe) : Prop :=
  let m := atCode c.2.2.2
  Shape c.1 c.2.1 c.2.2.1 ∧ m 0 = 0 ∧ m 1 = 1 ∧
  (∀ x : Label, x ∈ ({0,1,2,3} : Finset Label) → m x ∈ ({0,1,2,3} : Finset Label)) ∧
  (∀ x : Label, ∃ y : Label, m y = x) ∧
  (∀ x y : Label, m (x ^^^ y) = m x ^^^ m y) ∧
  ((Pull c.2.2.2 i 0 ∧ Pull c.2.2.2 j c.1) ∨ (Pull c.2.2.2 j 0 ∧ Pull c.2.2.2 i c.1)) ∧
  ((Pull c.2.2.2 k c.2.1 ∧ Pull c.2.2.2 l c.2.2.1) ∨
   (Pull c.2.2.2 l c.2.1 ∧ Pull c.2.2.2 k c.2.2.1))

abbrev Part (i : Fin 8) : Prop :=
  ∀ j k l : Fin 8, i < j → k < l → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
    Law i j k l (pick i j k l)

private theorem part0 : Part 0 := by decide +kernel
private theorem part1 : Part 1 := by decide +kernel
private theorem part2 : Part 2 := by decide +kernel
private theorem part3 : Part 3 := by decide +kernel
private theorem part4 : Part 4 := by decide +kernel
private theorem part5 : Part 5 := by decide +kernel
private theorem part6 : Part 6 := by decide +kernel
private theorem part7 : Part 7 := by decide +kernel

theorem book_checked (i : Fin 8) : Part i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 :=
    (by decide : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) i
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7

def pattern (r s h t : Fin 8) : Kind :=
  if t = 0 ∨ t = r then .F else if t = s ∨ t = h then .E else .T

theorem ordered_pair (tag : Fin 8 → Kind) (kind : Kind) (two : tally tag kind = 2) :
    ∃ i j : Fin 8, i < j ∧ ∀ t, tag t = kind ↔ t = i ∨ t = j := by
  unfold tally at two
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp two
  have both (t : Fin 8) : tag t = kind ↔ t = u ∨ t = v := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = kind) ↔ t = u ∨ t = v := by
      rw [eq,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨u,v,lt,both⟩
  · exact ⟨v,u,lt,fun t => (both t).trans or_comm⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

private theorem word_xor (ch : Chart C U) (i j : Label) :
    smallWord (i ^^^ j) = smallWord i + smallWord j := by
  apply ch.a.injective
  rw [map_add]
  exact chart_xor ch.a i j

theorem realize (p : Parent C U) (ch : Chart C U) {i j k l : Fin 8} {c : Recipe}
    (ok : Law i j k l c) :
    ∃ G : Word 4 ≃ᵃ[F] Word 4, Stable ch G ∧
      ∀ x : Label, G.linear (smallWord x) = smallWord (atCode c.2.2.2 x) := by
  obtain ⟨_,h0,h1,hK,surj,hadd,_,_⟩ := ok
  let m := atCode c.2.2.2
  let f (x : Word 4) := smallWord (m (Example50.enumSmall.symm x))
  have readF (i : Label) : f (smallWord i) = smallWord (m i) := by
    change smallWord (m (Example50.enumSmall.symm (Example50.enumSmall i))) = _
    rw [Equiv.symm_apply_apply]
  have addF (x y : Word 4) : f (x+y) = f x + f y := by
    obtain ⟨a,rfl⟩ := Example50.enumSmall.surjective x
    obtain ⟨b,rfl⟩ := Example50.enumSmall.surjective y
    change f (smallWord a + smallWord b) = f (smallWord a) + f (smallWord b)
    rw [← word_xor ch a b, readF (a ^^^ b), readF a, readF b]
    unfold m
    rw [hadd a b,word_xor ch]
  have zeroF : f 0 = 0 := by
    have e := readF 0
    unfold m at e
    rw [h0, show smallWord 0 = 0 by decide] at e
    exact e
  let L : Word 4 →ₗ[F] Word 4 :=
    { toFun := f
      map_add' := addF
      map_smul' := by
        intro r x
        change f (r • x) = r • f x
        rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) r with rfl | rfl <;> simp [zeroF] }
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨a,rfl⟩ := Example50.enumSmall.surjective y
    obtain ⟨b,hb⟩ := surj a
    exact ⟨smallWord b, (readF b).trans (congrArg smallWord hb)⟩
  let M := LinearEquiv.ofBijective L (Finite.surjective_iff_bijective.mp sur)
  refine ⟨place M 0,⟨(readF 1).trans (congrArg smallWord h1),?_⟩,readF⟩
  intro x hx
  rw [oldK,chartK_eq p ch] at hx ⊢
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨m a,hK a ha,(readF a).symm⟩

theorem charts (p : Parent C U) (fam : Family pos ch)
    (two : tally fam.tag .F = 2) (etwo : tally fam.tag .E = 2) :
    ∃ (r s h : Fin 8) (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8),
      Shape r s h ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern r s h t := by
  obtain ⟨i,j,ij,hF⟩ := ordered_pair fam.tag .F two
  obtain ⟨k,l,kl,hE⟩ := ordered_pair fam.tag .E etwo
  have dis (x : Fin 8) (hx : x = k ∨ x = l) : ¬(x = i ∨ x = j) := by
    intro a
    have eq := ((hF x).mpr a).symm.trans ((hE x).mpr hx)
    cases eq
  have dk := dis k (.inl rfl)
  have dl := dis l (.inr rfl)
  let c := pick i j k l
  have ok : Law i j k l c := book_checked i j k l ij kl
    (fun e => dk (.inl e)) (fun e => dk (.inr e)) (fun e => dl (.inl e)) (fun e => dl (.inr e))
  obtain ⟨G,st,readG⟩ := realize p ch ok
  obtain ⟨idx,dual⟩ := odd_equiv G st.fixes
  obtain ⟨shape,_,_,_,_,_,hf,he⟩ := ok
  refine ⟨c.1,c.2.1,c.2.2.1,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = c.1 := by
    rw [hF]
    rcases hf with ⟨hi,hj⟩|⟨hj,hi⟩
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  have ee : fam.tag (idx t) = .E ↔ t = c.2.1 ∨ t = c.2.2.1 := by
    rw [hE]
    rcases he with ⟨hk,hl⟩|⟨hl,hk⟩
    · rw [← recover_index dual readG hk,← recover_index dual readG hl,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← recover_index dual readG hk,← recover_index dual readG hl,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  unfold pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact ee.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | E => exact (b (ee.mp eq)).elim
    | T => rfl


#check book_checked
#check ordered_pair
#check realize
#check charts
#print axioms book_checked
#print axioms ordered_pair
#print axioms realize
#print axioms charts

end
end Binary73.F2E2

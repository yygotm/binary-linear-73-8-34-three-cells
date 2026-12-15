import Binary73.F2Chart100
import Binary73.F2Chart103

namespace Binary73.F1E3
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- F is normalized to 0. The other three entries designate E, in order. -/
abbrev Triple := Fin 8 × Fin 8 × Fin 8
def triples : List Triple := [(1,2,3),(1,2,4),(1,2,5),(1,3,5),(2,4,6)]

/-- Target E triple, auxiliary pull to 1, and the sixteen nibbles of the map. -/
abbrev Plan := Triple × Fin 8 × ℕ

def book : List (List (Triple × Plan)) := [
  [
    ((1,2,3),(1,2,3),3,0x5476ba98dcfe3210),
    ((1,2,4),(1,2,4),1,0xfedc7654ba983210),
    ((1,2,5),(1,2,5),5,0xdcfe98ba76543210),
    ((1,2,6),(1,2,4),1,0x7654ba98fedc3210),
    ((1,2,7),(1,2,5),7,0x547698bafedc3210),
    ((1,3,4),(1,2,5),3,0xdcfe5476ba983210),
    ((1,3,5),(1,3,5),3,0x5476ba98dcfe3210),
    ((1,3,6),(1,2,5),3,0x5476dcfeba983210),
    ((1,3,7),(1,3,5),1,0x7654ba98fedc3210),
    ((1,4,5),(1,2,3),5,0x98ba7654dcfe3210),
    ((1,4,6),(1,2,4),1,0xba987654fedc3210),
    ((1,4,7),(1,2,5),7,0x98ba5476fedc3210),
    ((1,5,6),(1,2,5),5,0x98badcfe76543210),
    ((1,5,7),(1,3,5),7,0x547698bafedc3210),
    ((1,6,7),(1,2,3),7,0x5476fedc98ba3210),
    ((2,3,4),(1,2,4),3,0xdcfe5476ba983210),
    ((2,3,5),(1,2,5),3,0x5476ba98dcfe3210),
    ((2,3,6),(1,2,4),3,0x5476ba98dcfe3210),
    ((2,3,7),(1,2,5),3,0xdcfeba9854763210),
    ((2,4,5),(1,2,4),5,0xdcfe765498ba3210),
    ((2,4,6),(2,4,6),7,0x547698bafedc3210),
    ((2,4,7),(1,2,4),7,0xfedc547698ba3210),
    ((2,5,6),(1,2,4),5,0x765498badcfe3210),
    ((2,5,7),(1,2,3),7,0x547698bafedc3210),
    ((2,6,7),(1,2,4),7,0x547698bafedc3210),
    ((3,4,5),(1,2,5),5,0x98ba7654dcfe3210),
    ((3,4,6),(1,2,4),3,0xba985476dcfe3210),
    ((3,4,7),(1,2,3),7,0x98ba5476fedc3210),
    ((3,5,6),(1,2,3),3,0x5476dcfeba983210),
    ((3,5,7),(1,3,5),5,0x765498badcfe3210),
    ((3,6,7),(1,2,5),7,0x98bafedc54763210),
    ((4,5,6),(1,2,4),5,0x98ba7654dcfe3210),
    ((4,5,7),(1,2,5),5,0xdcfe765498ba3210),
    ((4,6,7),(1,2,4),7,0x98ba5476fedc3210),
    ((5,6,7),(1,2,5),7,0x5476fedc98ba3210)],
  [
    ((0,2,3),(1,2,3),2,0x5467ab98dcef2310),
    ((0,2,4),(1,3,5),2,0x5467ab98dcef2310),
    ((0,2,5),(1,2,5),2,0xdcef5467ab982310),
    ((0,2,6),(1,3,5),0,0x6754ab98efdc2310),
    ((0,2,7),(1,2,5),2,0x5467dcefab982310),
    ((0,3,4),(1,2,5),4,0xdcef98ab67542310),
    ((0,3,5),(1,2,4),0,0xefdc6754ab982310),
    ((0,3,6),(1,2,5),6,0x546798abefdc2310),
    ((0,3,7),(1,2,4),0,0x6754ab98efdc2310),
    ((0,4,5),(1,2,3),4,0x98ab6754dcef2310),
    ((0,4,6),(1,3,5),6,0x546798abefdc2310),
    ((0,4,7),(1,2,5),4,0x98abdcef67542310),
    ((0,5,6),(1,2,5),6,0x98ab5467efdc2310),
    ((0,5,7),(1,2,4),0,0xab986754efdc2310),
    ((0,6,7),(1,2,3),6,0x5467efdc98ab2310),
    ((2,3,4),(1,2,5),2,0x5467ab98dcef2310),
    ((2,3,5),(1,2,4),2,0xdcef5467ab982310),
    ((2,3,6),(1,2,5),2,0xdcefab9854672310),
    ((2,3,7),(1,2,4),2,0x5467ab98dcef2310),
    ((2,4,5),(1,2,5),4,0x98ab6754dcef2310),
    ((2,4,6),(1,3,5),4,0x675498abdcef2310),
    ((2,4,7),(1,2,3),2,0x5467dcefab982310),
    ((2,5,6),(1,2,3),6,0x98ab5467efdc2310),
    ((2,5,7),(1,2,4),2,0xab985467dcef2310),
    ((2,6,7),(1,2,5),6,0x98abefdc54672310),
    ((3,4,5),(1,2,4),4,0xdcef675498ab2310),
    ((3,4,6),(1,2,3),6,0x546798abefdc2310),
    ((3,4,7),(1,2,4),4,0x675498abdcef2310),
    ((3,5,6),(1,2,4),6,0xefdc546798ab2310),
    ((3,5,7),(2,4,6),6,0x546798abefdc2310),
    ((3,6,7),(1,2,4),6,0x546798abefdc2310),
    ((4,5,6),(1,2,5),4,0xdcef675498ab2310),
    ((4,5,7),(1,2,4),4,0x98ab6754dcef2310),
    ((4,6,7),(1,2,5),6,0x5467efdc98ab2310),
    ((5,6,7),(1,2,4),6,0x98ab5467efdc2310)],
  [
    ((0,1,3),(1,2,3),1,0x4567ba98cdef3210),
    ((0,1,4),(1,2,4),1,0x4567ba98cdef3210),
    ((0,1,5),(1,2,5),1,0xcdefba9845673210),
    ((0,1,6),(1,2,4),1,0xcdef4567ba983210),
    ((0,1,7),(1,2,5),1,0x4567ba98cdef3210),
    ((0,3,4),(1,2,4),3,0x6745ba98efcd3210),
    ((0,3,5),(1,2,5),5,0x456798baefcd3210),
    ((0,3,6),(1,2,4),3,0xefcd6745ba983210),
    ((0,3,7),(1,2,5),7,0xcdef98ba67453210),
    ((0,4,5),(1,2,4),5,0x456798baefcd3210),
    ((0,4,6),(2,4,6),5,0x456798baefcd3210),
    ((0,4,7),(1,2,4),7,0x674598bacdef3210),
    ((0,5,6),(1,2,4),5,0xefcd456798ba3210),
    ((0,5,7),(1,2,3),5,0x456798baefcd3210),
    ((0,6,7),(1,2,4),7,0xcdef674598ba3210),
    ((1,3,4),(1,2,5),1,0x4567cdefba983210),
    ((1,3,5),(1,3,5),3,0x6745ba98efcd3210),
    ((1,3,6),(1,2,5),1,0xcdef4567ba983210),
    ((1,3,7),(1,3,5),1,0x4567ba98cdef3210),
    ((1,4,5),(1,2,5),5,0x98baefcd45673210),
    ((1,4,6),(1,2,4),1,0xba984567cdef3210),
    ((1,4,7),(1,2,3),1,0x4567cdefba983210),
    ((1,5,6),(1,2,3),5,0x98ba4567efcd3210),
    ((1,5,7),(1,3,5),7,0x674598bacdef3210),
    ((1,6,7),(1,2,5),7,0x98ba6745cdef3210),
    ((3,4,5),(1,2,3),5,0x4567efcd98ba3210),
    ((3,4,6),(1,2,4),3,0xba986745efcd3210),
    ((3,4,7),(1,2,5),7,0x98bacdef67453210),
    ((3,5,6),(1,2,5),5,0x98ba4567efcd3210),
    ((3,5,7),(1,3,5),5,0x456798baefcd3210),
    ((3,6,7),(1,2,3),7,0x98ba6745cdef3210),
    ((4,5,6),(1,2,4),5,0x98ba4567efcd3210),
    ((4,5,7),(1,2,5),5,0x4567efcd98ba3210),
    ((4,6,7),(1,2,4),7,0x98ba6745cdef3210),
    ((5,6,7),(1,2,5),7,0xcdef674598ba3210)],
  [
    ((0,1,2),(1,2,3),0,0x4576ab98cdfe2310),
    ((0,1,4),(1,2,5),0,0xcdfeab9845762310),
    ((0,1,5),(1,2,4),0,0x4576ab98cdfe2310),
    ((0,1,6),(1,2,5),0,0x4576ab98cdfe2310),
    ((0,1,7),(1,2,4),0,0xcdfe4576ab982310),
    ((0,2,4),(1,3,5),2,0x7645ab98fecd2310),
    ((0,2,5),(1,2,5),0,0x4576cdfeab982310),
    ((0,2,6),(1,3,5),0,0x4576ab98cdfe2310),
    ((0,2,7),(1,2,5),0,0xcdfe4576ab982310),
    ((0,4,5),(1,2,5),4,0x98abfecd45762310),
    ((0,4,6),(1,3,5),6,0x764598abcdfe2310),
    ((0,4,7),(1,2,3),4,0x98ab4576fecd2310),
    ((0,5,6),(1,2,3),0,0x4576cdfeab982310),
    ((0,5,7),(1,2,4),0,0xab984576cdfe2310),
    ((0,6,7),(1,2,5),6,0x98ab7645cdfe2310),
    ((1,2,4),(1,2,5),4,0x457698abfecd2310),
    ((1,2,5),(1,2,4),2,0x7645ab98fecd2310),
    ((1,2,6),(1,2,5),6,0xcdfe98ab76452310),
    ((1,2,7),(1,2,4),2,0xfecd7645ab982310),
    ((1,4,5),(1,2,4),4,0x457698abfecd2310),
    ((1,4,6),(1,2,3),4,0x457698abfecd2310),
    ((1,4,7),(1,2,4),4,0xfecd457698ab2310),
    ((1,5,6),(1,2,4),6,0x764598abcdfe2310),
    ((1,5,7),(2,4,6),4,0x457698abfecd2310),
    ((1,6,7),(1,2,4),6,0xcdfe764598ab2310),
    ((2,4,5),(1,2,3),4,0x4576fecd98ab2310),
    ((2,4,6),(1,3,5),4,0x457698abfecd2310),
    ((2,4,7),(1,2,5),4,0x98ab4576fecd2310),
    ((2,5,6),(1,2,5),6,0x98abcdfe76452310),
    ((2,5,7),(1,2,4),2,0xab987645fecd2310),
    ((2,6,7),(1,2,3),6,0x98ab7645cdfe2310),
    ((4,5,6),(1,2,5),4,0x4576fecd98ab2310),
    ((4,5,7),(1,2,4),4,0x98ab4576fecd2310),
    ((4,6,7),(1,2,5),6,0xcdfe764598ab2310),
    ((5,6,7),(1,2,4),6,0x98ab7645cdfe2310)],
  [
    ((0,1,2),(1,2,4),1,0x89ab7654cdef3210),
    ((0,1,3),(1,2,5),1,0xcdef765489ab3210),
    ((0,1,5),(1,2,3),1,0x89ab7654cdef3210),
    ((0,1,6),(1,2,4),1,0xcdef765489ab3210),
    ((0,1,7),(1,2,5),1,0x89ab7654cdef3210),
    ((0,2,3),(1,2,4),3,0x89ab5476efcd3210),
    ((0,2,5),(1,2,4),5,0xab897654efcd3210),
    ((0,2,6),(2,4,6),3,0x547689abefcd3210),
    ((0,2,7),(1,2,4),7,0xab895476cdef3210),
    ((0,3,5),(1,2,5),3,0x89ab5476efcd3210),
    ((0,3,6),(1,2,4),3,0xefcd547689ab3210),
    ((0,3,7),(1,2,3),3,0x89ab5476efcd3210),
    ((0,5,6),(1,2,4),5,0xefcd7654ab893210),
    ((0,5,7),(1,2,5),7,0xcdef5476ab893210),
    ((0,6,7),(1,2,4),7,0xcdef5476ab893210),
    ((1,2,3),(1,2,5),3,0x5476efcd89ab3210),
    ((1,2,5),(1,2,5),1,0x89abcdef76543210),
    ((1,2,6),(1,2,4),1,0x765489abcdef3210),
    ((1,2,7),(1,2,3),7,0x5476cdefab893210),
    ((1,3,5),(1,3,5),3,0x547689abefcd3210),
    ((1,3,6),(1,2,3),3,0x547689abefcd3210),
    ((1,3,7),(1,3,5),1,0x765489abcdef3210),
    ((1,5,6),(1,2,5),1,0xcdef89ab76543210),
    ((1,5,7),(1,3,5),7,0x5476ab89cdef3210),
    ((1,6,7),(1,2,5),7,0x5476ab89cdef3210),
    ((2,3,5),(1,2,3),3,0x5476efcd89ab3210),
    ((2,3,6),(1,2,4),3,0x547689abefcd3210),
    ((2,3,7),(1,2,5),3,0x89abefcd54763210),
    ((2,5,6),(1,2,4),5,0x7654ab89efcd3210),
    ((2,5,7),(1,2,5),7,0x5476cdefab893210),
    ((2,6,7),(1,2,4),7,0x5476ab89cdef3210),
    ((3,5,6),(1,2,5),3,0x547689abefcd3210),
    ((3,5,7),(1,3,5),5,0x7654ab89efcd3210),
    ((3,6,7),(1,2,5),7,0xcdefab8954763210),
    ((5,6,7),(1,2,3),7,0x5476ab89cdef3210)],
  [
    ((0,1,2),(1,2,5),0,0xcdfe675489ba2310),
    ((0,1,3),(1,2,4),0,0x89ba6754cdfe2310),
    ((0,1,4),(1,2,3),0,0x89ba6754cdfe2310),
    ((0,1,6),(1,2,5),0,0x89ba6754cdfe2310),
    ((0,1,7),(1,2,4),0,0xcdfe675489ba2310),
    ((0,2,3),(1,2,5),2,0x5467fecd89ba2310),
    ((0,2,4),(1,3,5),2,0x546789bafecd2310),
    ((0,2,6),(1,3,5),0,0x675489bacdfe2310),
    ((0,2,7),(1,2,3),2,0x546789bafecd2310),
    ((0,3,4),(1,2,5),0,0x89bacdfe67542310),
    ((0,3,6),(1,2,3),6,0x5467cdfeba892310),
    ((0,3,7),(1,2,4),0,0x675489bacdfe2310),
    ((0,4,6),(1,3,5),6,0x5467ba89cdfe2310),
    ((0,4,7),(1,2,5),0,0xcdfe89ba67542310),
    ((0,6,7),(1,2,5),6,0x5467ba89cdfe2310),
    ((1,2,3),(1,2,4),2,0x89ba5467fecd2310),
    ((1,2,4),(1,2,5),2,0x89ba5467fecd2310),
    ((1,2,6),(1,2,3),2,0x89ba5467fecd2310),
    ((1,2,7),(1,2,4),2,0xfecd546789ba2310),
    ((1,3,4),(1,2,4),4,0xba896754fecd2310),
    ((1,3,6),(1,2,4),6,0xba895467cdfe2310),
    ((1,3,7),(2,4,6),2,0x546789bafecd2310),
    ((1,4,6),(1,2,5),6,0xcdfe5467ba892310),
    ((1,4,7),(1,2,4),4,0xfecd6754ba892310),
    ((1,6,7),(1,2,4),6,0xcdfe5467ba892310),
    ((2,3,4),(1,2,3),2,0x5467fecd89ba2310),
    ((2,3,6),(1,2,5),2,0x89bafecd54672310),
    ((2,3,7),(1,2,4),2,0x546789bafecd2310),
    ((2,4,6),(1,3,5),4,0x6754ba89fecd2310),
    ((2,4,7),(1,2,5),2,0x546789bafecd2310),
    ((2,6,7),(1,2,5),6,0xcdfeba8954672310),
    ((3,4,6),(1,2,5),6,0x5467cdfeba892310),
    ((3,4,7),(1,2,4),4,0x6754ba89fecd2310),
    ((3,6,7),(1,2,4),6,0x5467ba89cdfe2310),
    ((4,6,7),(1,2,3),6,0x5467ba89cdfe2310)],
  [
    ((0,1,2),(1,2,4),1,0x89ab4567fedc3210),
    ((0,1,3),(1,2,5),1,0x4567fedc89ab3210),
    ((0,1,4),(1,2,4),1,0x456789abfedc3210),
    ((0,1,5),(1,2,5),1,0x89abfedc45673210),
    ((0,1,7),(1,2,3),1,0x4567fedc89ab3210),
    ((0,2,3),(1,2,4),3,0x89ab6745dcfe3210),
    ((0,2,4),(2,4,6),1,0x456789abfedc3210),
    ((0,2,5),(1,2,4),5,0xab894567dcfe3210),
    ((0,2,7),(1,2,4),7,0xab896745fedc3210),
    ((0,3,4),(1,2,4),3,0x674589abdcfe3210),
    ((0,3,5),(1,2,3),5,0x4567dcfeab893210),
    ((0,3,7),(1,2,5),3,0x89abdcfe67453210),
    ((0,4,5),(1,2,4),5,0x4567ab89dcfe3210),
    ((0,4,7),(1,2,4),7,0x6745ab89fedc3210),
    ((0,5,7),(1,2,5),5,0x4567dcfeab893210),
    ((1,2,3),(1,2,5),3,0xdcfe674589ab3210),
    ((1,2,4),(1,2,4),1,0xfedc456789ab3210),
    ((1,2,5),(1,2,3),1,0x89ab4567fedc3210),
    ((1,2,7),(1,2,5),1,0x89ab4567fedc3210),
    ((1,3,4),(1,2,3),1,0x456789abfedc3210),
    ((1,3,5),(1,3,5),3,0x674589abdcfe3210),
    ((1,3,7),(1,3,5),1,0x456789abfedc3210),
    ((1,4,5),(1,2,5),5,0xdcfeab8945673210),
    ((1,4,7),(1,2,5),1,0x456789abfedc3210),
    ((1,5,7),(1,3,5),7,0x6745ab89fedc3210),
    ((2,3,4),(1,2,4),3,0xdcfe674589ab3210),
    ((2,3,5),(1,2,5),3,0x89ab6745dcfe3210),
    ((2,3,7),(1,2,3),3,0x89ab6745dcfe3210),
    ((2,4,5),(1,2,4),5,0xdcfe4567ab893210),
    ((2,4,7),(1,2,4),7,0xfedc6745ab893210),
    ((2,5,7),(1,2,5),5,0xdcfe4567ab893210),
    ((3,4,5),(1,2,5),5,0x4567ab89dcfe3210),
    ((3,4,7),(1,2,5),3,0xdcfe89ab67453210),
    ((3,5,7),(1,3,5),5,0x4567ab89dcfe3210),
    ((4,5,7),(1,2,3),5,0x4567ab89dcfe3210)],
  [
    ((0,1,2),(1,2,5),0,0x4576efdc89ba2310),
    ((0,1,3),(1,2,4),0,0x89ba4576efdc2310),
    ((0,1,4),(1,2,5),0,0x89baefdc45762310),
    ((0,1,5),(1,2,4),0,0x457689baefdc2310),
    ((0,1,6),(1,2,3),0,0x4576efdc89ba2310),
    ((0,2,3),(1,2,5),2,0xdcef764589ba2310),
    ((0,2,4),(1,3,5),2,0x764589badcef2310),
    ((0,2,5),(1,2,3),0,0x457689baefdc2310),
    ((0,2,6),(1,3,5),0,0x457689baefdc2310),
    ((0,3,4),(1,2,3),0,0x89ba4576efdc2310),
    ((0,3,5),(1,2,4),0,0xefdc457689ba2310),
    ((0,3,6),(1,2,5),0,0x89ba4576efdc2310),
    ((0,4,5),(1,2,5),4,0xdcefba8945762310),
    ((0,4,6),(1,3,5),6,0x7645ba89efdc2310),
    ((0,5,6),(1,2,5),0,0x457689baefdc2310),
    ((1,2,3),(1,2,4),2,0x89ba7645dcef2310),
    ((1,2,4),(1,2,3),4,0x4576dcefba892310),
    ((1,2,5),(1,2,4),2,0x764589badcef2310),
    ((1,2,6),(1,2,5),2,0x89badcef76452310),
    ((1,3,4),(1,2,4),4,0xba894576dcef2310),
    ((1,3,5),(2,4,6),0,0x457689baefdc2310),
    ((1,3,6),(1,2,4),6,0xba897645efdc2310),
    ((1,4,5),(1,2,4),4,0x4576ba89dcef2310),
    ((1,4,6),(1,2,5),4,0x4576dcefba892310),
    ((1,5,6),(1,2,4),6,0x7645ba89efdc2310),
    ((2,3,4),(1,2,5),2,0x89ba7645dcef2310),
    ((2,3,5),(1,2,4),2,0xdcef764589ba2310),
    ((2,3,6),(1,2,3),2,0x89ba7645dcef2310),
    ((2,4,5),(1,2,5),4,0x4576ba89dcef2310),
    ((2,4,6),(1,3,5),4,0x4576ba89dcef2310),
    ((2,5,6),(1,2,5),2,0xdcef89ba76452310),
    ((3,4,5),(1,2,4),4,0xdcef4576ba892310),
    ((3,4,6),(1,2,5),4,0xdcef4576ba892310),
    ((3,5,6),(1,2,4),6,0xefdc7645ba892310),
    ((4,5,6),(1,2,3),4,0x4576ba89dcef2310)]]

def recipe (i k l d : Fin 8) : Plan :=
  let xs := (book[i.val]?).getD []
  match xs.find? (fun e => decide (e.1 = (k,l,d))) with
  | some entry => entry.2
  | none => ((0,0,0),0,0)

abbrev Moves (k l d : Fin 8) (q : Triple) (n : ℕ) : Prop :=
  (Binary73.F2E1.Pull n k q.1 ∧ Binary73.F2E1.Pull n l q.2.1 ∧ Binary73.F2E1.Pull n d q.2.2) ∨
  (Binary73.F2E1.Pull n k q.1 ∧ Binary73.F2E1.Pull n d q.2.1 ∧ Binary73.F2E1.Pull n l q.2.2) ∨
  (Binary73.F2E1.Pull n l q.1 ∧ Binary73.F2E1.Pull n k q.2.1 ∧ Binary73.F2E1.Pull n d q.2.2) ∨
  (Binary73.F2E1.Pull n l q.1 ∧ Binary73.F2E1.Pull n d q.2.1 ∧ Binary73.F2E1.Pull n k q.2.2) ∨
  (Binary73.F2E1.Pull n d q.1 ∧ Binary73.F2E1.Pull n k q.2.1 ∧ Binary73.F2E1.Pull n l q.2.2) ∨
  (Binary73.F2E1.Pull n d q.1 ∧ Binary73.F2E1.Pull n l q.2.1 ∧ Binary73.F2E1.Pull n k q.2.2)

abbrev Law (i k l d : Fin 8) (c : Plan) : Prop :=
  c.1 ∈ triples ∧ Binary73.F2E6.Law i c.2.1 (1,c.2.2) ∧
    Binary73.F2E1.Pull c.2.2 i 0 ∧ Moves k l d c.1 c.2.2

private def andD {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∧ q) := by
  letI : Decidable p := dp
  letI : Decidable q := dq
  infer_instance

private def orD {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∨ q) := by
  letI : Decidable p := dp
  letI : Decidable q := dq
  infer_instance

private def linearD (i j : Fin 8) (c : Binary73.F2E6.Recipe) : Decidable (Binary73.F2E6.Law i j c) := by
  unfold Binary73.F2E6.Law
  refine andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ ?_)))))
  all_goals infer_instance

private def movesD (k l d : Fin 8) (q : Triple) (n : ℕ) : Decidable (Moves k l d q n) := by
  unfold Moves
  refine orD ?_ (orD ?_ (orD ?_ (orD ?_ (orD ?_ ?_))))
  all_goals infer_instance

private def lawD (i k l d : Fin 8) (c : Plan) : Decidable (Law i k l d c) := by
  unfold Law
  exact andD (inferInstance : Decidable (c.1 ∈ triples))
    (andD (linearD i c.2.1 (1,c.2.2))
      (andD (inferInstance : Decidable (Binary73.F2E1.Pull c.2.2 i 0))
        (movesD k l d c.1 c.2.2)))

private def entryOK (i k l d : Fin 8) : Bool :=
  if k < l ∧ l < d ∧ k ≠ i ∧ l ≠ i ∧ d ≠ i then
    @decide _ (lawD i k l d (recipe i k l d))
  else true

abbrev Part (i : Fin 8) : Prop :=
  ∀ k l d : Fin 8, k < l → l < d → k ≠ i → l ≠ i → d ≠ i →
    Law i k l d (recipe i k l d)

private abbrev Flat (i : Fin 8) : Prop := ∀ k l d : Fin 8, entryOK i k l d = true

private theorem part_of_flat {i : Fin 8} (ok : Flat i) : Part i := by
  intro k l d kl ld ki li di
  have h := ok k l d
  unfold entryOK at h
  rw [if_pos (show k < l ∧ l < d ∧ k ≠ i ∧ l ≠ i ∧ d ≠ i from ⟨kl,ld,ki,li,di⟩)] at h
  exact @of_decide_eq_true _ (lawD i k l d (recipe i k l d)) h

private theorem part0 : Part 0 := part_of_flat (i := 0) (by decide +kernel)
private theorem part1 : Part 1 := part_of_flat (i := 1) (by decide +kernel)
private theorem part2 : Part 2 := part_of_flat (i := 2) (by decide +kernel)
private theorem part3 : Part 3 := part_of_flat (i := 3) (by decide +kernel)
private theorem part4 : Part 4 := part_of_flat (i := 4) (by decide +kernel)
private theorem part5 : Part 5 := part_of_flat (i := 5) (by decide +kernel)
private theorem part6 : Part 6 := part_of_flat (i := 6) (by decide +kernel)
private theorem part7 : Part 7 := part_of_flat (i := 7) (by decide +kernel)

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

#check Binary73.F1E3.Triple
#check Binary73.F1E3.triples
#check Binary73.F1E3.Plan
#check Binary73.F1E3.book
#check Binary73.F1E3.recipe
#check Binary73.F1E3.Moves
#check Binary73.F1E3.Law
#check Binary73.F1E3.Part
#check Binary73.F1E3.book_checked

#print axioms Binary73.F1E3.Triple
#print axioms Binary73.F1E3.triples
#print axioms Binary73.F1E3.Plan
#print axioms Binary73.F1E3.book
#print axioms Binary73.F1E3.recipe
#print axioms Binary73.F1E3.Moves
#print axioms Binary73.F1E3.Law
#print axioms Binary73.F1E3.Part
#print axioms Binary73.F1E3.book_checked

end Binary73.F1E3

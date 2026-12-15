import Binary73.F1Book114
import Binary73.F2Chart100
import Binary73.F2Chart103

namespace Binary73.E5T3
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- The triple lists all T indices. The two auxiliaries only certify the linear map. -/
def triples : List Binary73.F1E3.Triple := [(0,1,2),(0,2,4)]
abbrev Plan := Binary73.F1E3.Triple × Fin 8 × Fin 8 × ℕ

def book : List (Binary73.F1E3.Triple × Plan) := [
  ((0,1,2),(0,1,2),0,1,0x7654ba98fedc3210),
  ((0,1,3),(0,1,2),1,0,0x6754ab98efdc2310),
  ((0,1,4),(0,1,2),0,1,0xba987654fedc3210),
  ((0,1,5),(0,1,2),1,0,0xab986754efdc2310),
  ((0,1,6),(0,1,2),0,1,0x7654fedcba983210),
  ((0,1,7),(0,1,2),1,0,0x6754efdcab982310),
  ((0,2,3),(0,1,2),0,3,0x5476ba98dcfe3210),
  ((0,2,4),(0,2,4),0,1,0xfedc7654ba983210),
  ((0,2,5),(0,1,2),0,5,0x765498badcfe3210),
  ((0,2,6),(0,2,4),0,1,0x7654ba98fedc3210),
  ((0,2,7),(0,1,2),0,7,0x547698bafedc3210),
  ((0,3,4),(0,1,2),0,3,0xba985476dcfe3210),
  ((0,3,5),(0,1,2),3,0,0x4576cdfeab982310),
  ((0,3,6),(0,1,2),0,3,0x5476dcfeba983210),
  ((0,3,7),(0,1,2),3,0,0xab984576cdfe2310),
  ((0,4,5),(0,1,2),0,5,0x98ba7654dcfe3210),
  ((0,4,6),(0,2,4),0,1,0xba987654fedc3210),
  ((0,4,7),(0,1,2),0,7,0x98ba5476fedc3210),
  ((0,5,6),(0,1,2),0,5,0x7654dcfe98ba3210),
  ((0,5,7),(0,1,2),5,0,0x675489bacdfe2310),
  ((0,6,7),(0,1,2),0,7,0x5476fedc98ba3210),
  ((1,2,3),(0,1,2),1,2,0x5467ab98dcef2310),
  ((1,2,4),(0,1,2),2,1,0x4567cdefba983210),
  ((1,2,5),(0,1,2),1,2,0xab985467dcef2310),
  ((1,2,6),(0,1,2),2,1,0xba984567cdef3210),
  ((1,2,7),(0,1,2),1,2,0x5467dcefab982310),
  ((1,3,4),(0,1,2),1,4,0x675498abdcef2310),
  ((1,3,5),(0,2,4),1,0,0xefdc6754ab982310),
  ((1,3,6),(0,1,2),1,6,0x546798abefdc2310),
  ((1,3,7),(0,2,4),1,0,0x6754ab98efdc2310),
  ((1,4,5),(0,1,2),1,4,0x98ab6754dcef2310),
  ((1,4,6),(0,1,2),4,1,0x765489abcdef3210),
  ((1,4,7),(0,1,2),1,4,0x6754dcef98ab2310),
  ((1,5,6),(0,1,2),1,6,0x98ab5467efdc2310),
  ((1,5,7),(0,2,4),1,0,0xab986754efdc2310),
  ((1,6,7),(0,1,2),1,6,0x5467efdc98ab2310),
  ((2,3,4),(0,1,2),2,3,0x6745efcdba983210),
  ((2,3,5),(0,1,2),3,2,0x7645fecdab982310),
  ((2,3,6),(0,1,2),2,3,0xba986745efcd3210),
  ((2,3,7),(0,1,2),3,2,0xab987645fecd2310),
  ((2,4,5),(0,1,2),2,5,0x4567efcd98ba3210),
  ((2,4,6),(0,2,4),2,1,0xba984567cdef3210),
  ((2,4,7),(0,1,2),2,7,0x6745cdef98ba3210),
  ((2,5,6),(0,1,2),2,5,0x98ba4567efcd3210),
  ((2,5,7),(0,1,2),5,2,0x546789bafecd2310),
  ((2,6,7),(0,1,2),2,7,0x98ba6745cdef3210),
  ((3,4,5),(0,1,2),3,4,0x4576fecd98ab2310),
  ((3,4,6),(0,1,2),4,3,0x547689abefcd3210),
  ((3,4,7),(0,1,2),3,4,0x98ab4576fecd2310),
  ((3,5,6),(0,1,2),3,6,0x7645cdfe98ab2310),
  ((3,5,7),(0,2,4),3,0,0xab984576cdfe2310),
  ((3,6,7),(0,1,2),3,6,0x98ab7645cdfe2310),
  ((4,5,6),(0,1,2),4,5,0x7654ab89efcd3210),
  ((4,5,7),(0,1,2),5,4,0x6754ba89fecd2310),
  ((4,6,7),(0,1,2),4,7,0x5476ab89cdef3210),
  ((5,6,7),(0,1,2),5,6,0x5467ba89cdfe2310)]

def recipe (k l d : Fin 8) : Plan :=
  match book.find? (fun e => decide (e.1 = (k,l,d))) with
  | some entry => entry.2
  | none => ((0,0,0),0,0,0)

abbrev Law (k l d : Fin 8) (c : Plan) : Prop :=
  c.1 ∈ triples ∧ Binary73.F2E6.Law c.2.1 c.2.2.1 (1,c.2.2.2) ∧
    Binary73.F1E3.Moves k l d c.1 c.2.2.2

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

private def movesD (k l d : Fin 8) (q : Binary73.F1E3.Triple) (n : ℕ) : Decidable (Binary73.F1E3.Moves k l d q n) := by
  unfold Binary73.F1E3.Moves
  refine orD ?_ (orD ?_ (orD ?_ (orD ?_ (orD ?_ ?_))))
  all_goals infer_instance

private def lawD (k l d : Fin 8) (c : Plan) : Decidable (Law k l d c) := by
  unfold Law
  exact andD (inferInstance : Decidable (c.1 ∈ triples))
    (andD (linearD c.2.1 c.2.2.1 (1,c.2.2.2)) (movesD k l d c.1 c.2.2.2))

private def entryOK (k l d : Fin 8) : Bool :=
  if k < l ∧ l < d then @decide _ (lawD k l d (recipe k l d)) else true

theorem book_checked (k l d : Fin 8) (kl : k < l) (ld : l < d) :
    Law k l d (recipe k l d) := by
  have h := (by decide +kernel : ∀ u v w : Fin 8, entryOK u v w = true) k l d
  rw [entryOK,if_pos (show k < l ∧ l < d from ⟨kl,ld⟩)] at h
  exact @of_decide_eq_true _ (lawD k l d (recipe k l d)) h

#check Binary73.E5T3.triples
#check Binary73.E5T3.Plan
#check Binary73.E5T3.book
#check Binary73.E5T3.recipe
#check Binary73.E5T3.Law
#check Binary73.E5T3.book_checked

#print axioms Binary73.E5T3.triples
#print axioms Binary73.E5T3.Plan
#print axioms Binary73.E5T3.book
#print axioms Binary73.E5T3.recipe
#print axioms Binary73.E5T3.Law
#print axioms Binary73.E5T3.book_checked

end Binary73.E5T3

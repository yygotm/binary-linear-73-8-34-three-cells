import Binary73.F2Chart100
import Binary73.F2Chart103

namespace Binary73.F1E6
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- Ordered F,T indices. The diagonal is never used. -/
def book : List (List Binary73.F2E6.Recipe) := [
  [(0,0),(1,0x7654ba98fedc3210),(2,0x547698bafedc3210),(1,0x5476ba98dcfe3210),(2,0x98ba5476fedc3210),(1,0x765498badcfe3210),(2,0x5476dcfeba983210),(1,0x547698bafedc3210)],
  [(1,0x6754ab98efdc2310),(0,0),(1,0x5467ab98dcef2310),(2,0x546798abefdc2310),(1,0x675498abdcef2310),(2,0x98ab5467efdc2310),(1,0x546798abefdc2310),(2,0x5467dcefab982310)],
  [(2,0x456798baefcd3210),(1,0x4567ba98cdef3210),(0,0),(1,0x6745ba98efcd3210),(2,0x4567cdefba983210),(1,0x456798baefcd3210),(2,0x98ba4567efcd3210),(1,0x674598bacdef3210)],
  [(1,0x4576ab98cdfe2310),(2,0x457698abfecd2310),(1,0x7645ab98fecd2310),(0,0),(1,0x457698abfecd2310),(2,0x4576cdfeab982310),(1,0x764598abcdfe2310),(2,0x98ab4576fecd2310)],
  [(2,0x89ab5476efcd3210),(1,0x765489abcdef3210),(2,0x5476cdefab893210),(1,0x547689abefcd3210),(0,0),(1,0x7654ab89efcd3210),(2,0x547689abefcd3210),(1,0x5476ab89cdef3210)],
  [(1,0x675489bacdfe2310),(2,0x89ba5467fecd2310),(1,0x546789bafecd2310),(2,0x5467cdfeba892310),(1,0x6754ba89fecd2310),(0,0),(1,0x5467ba89cdfe2310),(2,0x546789bafecd2310)],
  [(2,0x4567dcfeab893210),(1,0x456789abfedc3210),(2,0x89ab4567fedc3210),(1,0x674589abdcfe3210),(2,0x456789abfedc3210),(1,0x4567ab89dcfe3210),(0,0),(1,0x6745ab89fedc3210)],
  [(1,0x457689baefdc2310),(2,0x4576dcefba892310),(1,0x764589badcef2310),(2,0x89ba4576efdc2310),(1,0x4576ba89dcef2310),(2,0x457689baefdc2310),(1,0x7645ba89efdc2310),(0,0)]]

def recipe (i j : Fin 8) : Binary73.F2E6.Recipe :=
  (((book[i.val]?).getD [])[j.val]?).getD (0,0)

abbrev Law (i j : Fin 8) (c : Binary73.F2E6.Recipe) : Prop :=
  Binary73.F2E6.Law i j c ∧ Binary73.F2E1.Pull c.2 i 0 ∧ Binary73.F2E1.Pull c.2 j c.1

private def andD {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∧ q) := by
  letI : Decidable p := dp
  letI : Decidable q := dq
  infer_instance

private def linearD (i j : Fin 8) (c : Binary73.F2E6.Recipe) : Decidable (Binary73.F2E6.Law i j c) := by
  unfold Binary73.F2E6.Law
  refine andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ ?_)))))
  all_goals infer_instance

private def lawD (i j : Fin 8) (c : Binary73.F2E6.Recipe) : Decidable (Law i j c) :=
  andD (linearD i j c) (andD (inferInstance : Decidable (Binary73.F2E1.Pull c.2 i 0))
    (inferInstance : Decidable (Binary73.F2E1.Pull c.2 j c.1)))

private def entryOK (i j : Fin 8) : Bool :=
  if i ≠ j then @decide _ (lawD i j (recipe i j)) else true

theorem book_checked (i j : Fin 8) (ij : i ≠ j) : Law i j (recipe i j) := by
  have h := (by decide +kernel : ∀ x y : Fin 8, entryOK x y = true) i j
  rw [entryOK,if_pos ij] at h
  exact @of_decide_eq_true _ (lawD i j (recipe i j)) h

#check Binary73.F1E6.book
#check Binary73.F1E6.recipe
#check Binary73.F1E6.Law
#check Binary73.F1E6.book_checked

#print axioms Binary73.F1E6.book
#print axioms Binary73.F1E6.recipe
#print axioms Binary73.F1E6.Law
#print axioms Binary73.F1E6.book_checked

end Binary73.F1E6

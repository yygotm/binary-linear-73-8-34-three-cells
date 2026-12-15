import Binary73.F2Chart100
import Binary73.F2Chart103

namespace Binary73.F1E5
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- T positions, ordered in the old chart. The image pair is unordered. -/
abbrev PairPos := Fin 8 × Fin 8
def pairs : List PairPos := [(1,2),(1,3),(2,4)]
abbrev Plan := PairPos × Fin 8 × ℕ

def book : List (List (PairPos × Plan)) := [
  [
    ((1,2),(1,2),1,0x7654ba98fedc3210),
    ((1,3),(1,3),3,0x5476ba98dcfe3210),
    ((1,4),(1,2),1,0xba987654fedc3210),
    ((1,5),(1,3),5,0x98ba7654dcfe3210),
    ((1,6),(1,2),1,0x7654fedcba983210),
    ((1,7),(1,3),7,0x5476fedc98ba3210),
    ((2,3),(1,2),3,0x5476ba98dcfe3210),
    ((2,4),(2,4),3,0xdcfe5476ba983210),
    ((2,5),(1,2),5,0x765498badcfe3210),
    ((2,6),(2,4),7,0x547698bafedc3210),
    ((2,7),(1,2),7,0x547698bafedc3210),
    ((3,4),(1,2),3,0xba985476dcfe3210),
    ((3,5),(1,3),3,0x5476dcfeba983210),
    ((3,6),(1,2),3,0x5476dcfeba983210),
    ((3,7),(1,3),7,0x98ba5476fedc3210),
    ((4,5),(1,2),5,0x98ba7654dcfe3210),
    ((4,6),(2,4),7,0x98ba5476fedc3210),
    ((4,7),(1,2),7,0x98ba5476fedc3210),
    ((5,6),(1,2),5,0x7654dcfe98ba3210),
    ((5,7),(1,3),7,0x547698bafedc3210),
    ((6,7),(1,2),7,0x5476fedc98ba3210)
  ],
  [
    ((0,2),(1,3),2,0x5467ab98dcef2310),
    ((0,3),(1,2),0,0x6754ab98efdc2310),
    ((0,4),(1,3),4,0x98ab6754dcef2310),
    ((0,5),(1,2),0,0xab986754efdc2310),
    ((0,6),(1,3),6,0x5467efdc98ab2310),
    ((0,7),(1,2),0,0x6754efdcab982310),
    ((2,3),(1,2),2,0x5467ab98dcef2310),
    ((2,4),(1,3),2,0x5467dcefab982310),
    ((2,5),(1,2),2,0xab985467dcef2310),
    ((2,6),(1,3),6,0x98ab5467efdc2310),
    ((2,7),(1,2),2,0x5467dcefab982310),
    ((3,4),(1,2),4,0x675498abdcef2310),
    ((3,5),(2,4),2,0xdcef5467ab982310),
    ((3,6),(1,2),6,0x546798abefdc2310),
    ((3,7),(2,4),6,0x546798abefdc2310),
    ((4,5),(1,2),4,0x98ab6754dcef2310),
    ((4,6),(1,3),6,0x546798abefdc2310),
    ((4,7),(1,2),4,0x6754dcef98ab2310),
    ((5,6),(1,2),6,0x98ab5467efdc2310),
    ((5,7),(2,4),6,0x98ab5467efdc2310),
    ((6,7),(1,2),6,0x5467efdc98ab2310)
  ],
  [
    ((0,1),(1,2),1,0x4567ba98cdef3210),
    ((0,3),(1,2),3,0x6745ba98efcd3210),
    ((0,4),(2,4),5,0x456798baefcd3210),
    ((0,5),(1,2),5,0x456798baefcd3210),
    ((0,6),(2,4),1,0xcdef4567ba983210),
    ((0,7),(1,2),7,0x674598bacdef3210),
    ((1,3),(1,3),1,0x4567ba98cdef3210),
    ((1,4),(1,2),1,0x4567cdefba983210),
    ((1,5),(1,3),5,0x98ba4567efcd3210),
    ((1,6),(1,2),1,0xba984567cdef3210),
    ((1,7),(1,3),1,0x4567cdefba983210),
    ((3,4),(1,2),3,0x6745efcdba983210),
    ((3,5),(1,3),5,0x4567efcd98ba3210),
    ((3,6),(1,2),3,0xba986745efcd3210),
    ((3,7),(1,3),7,0x98ba6745cdef3210),
    ((4,5),(1,2),5,0x4567efcd98ba3210),
    ((4,6),(2,4),5,0x98ba4567efcd3210),
    ((4,7),(1,2),7,0x6745cdef98ba3210),
    ((5,6),(1,2),5,0x98ba4567efcd3210),
    ((5,7),(1,3),5,0x456798baefcd3210),
    ((6,7),(1,2),7,0x98ba6745cdef3210)
  ],
  [
    ((0,1),(1,2),0,0x4576ab98cdfe2310),
    ((0,2),(1,3),0,0x4576ab98cdfe2310),
    ((0,4),(1,3),4,0x98ab4576fecd2310),
    ((0,5),(1,2),0,0x4576cdfeab982310),
    ((0,6),(1,3),0,0x4576cdfeab982310),
    ((0,7),(1,2),0,0xab984576cdfe2310),
    ((1,2),(1,2),2,0x7645ab98fecd2310),
    ((1,4),(1,2),4,0x457698abfecd2310),
    ((1,5),(2,4),4,0x457698abfecd2310),
    ((1,6),(1,2),6,0x764598abcdfe2310),
    ((1,7),(2,4),0,0xcdfe4576ab982310),
    ((2,4),(1,3),4,0x4576fecd98ab2310),
    ((2,5),(1,2),2,0x7645fecdab982310),
    ((2,6),(1,3),6,0x98ab7645cdfe2310),
    ((2,7),(1,2),2,0xab987645fecd2310),
    ((4,5),(1,2),4,0x4576fecd98ab2310),
    ((4,6),(1,3),4,0x457698abfecd2310),
    ((4,7),(1,2),4,0x98ab4576fecd2310),
    ((5,6),(1,2),6,0x7645cdfe98ab2310),
    ((5,7),(2,4),4,0x98ab4576fecd2310),
    ((6,7),(1,2),6,0x98ab7645cdfe2310)
  ],
  [
    ((0,1),(1,2),1,0x89ab7654cdef3210),
    ((0,2),(2,4),3,0x89ab5476efcd3210),
    ((0,3),(1,2),3,0x89ab5476efcd3210),
    ((0,5),(1,2),5,0xab897654efcd3210),
    ((0,6),(2,4),7,0xcdef5476ab893210),
    ((0,7),(1,2),7,0xab895476cdef3210),
    ((1,2),(1,2),1,0x7654cdef89ab3210),
    ((1,3),(1,3),3,0x547689abefcd3210),
    ((1,5),(1,3),1,0x89ab7654cdef3210),
    ((1,6),(1,2),1,0x765489abcdef3210),
    ((1,7),(1,3),7,0x5476cdefab893210),
    ((2,3),(1,2),3,0x5476efcd89ab3210),
    ((2,5),(1,2),5,0x7654efcdab893210),
    ((2,6),(2,4),3,0x547689abefcd3210),
    ((2,7),(1,2),7,0x5476cdefab893210),
    ((3,5),(1,3),3,0x5476efcd89ab3210),
    ((3,6),(1,2),3,0x547689abefcd3210),
    ((3,7),(1,3),3,0x89ab5476efcd3210),
    ((5,6),(1,2),5,0x7654ab89efcd3210),
    ((5,7),(1,3),7,0x5476ab89cdef3210),
    ((6,7),(1,2),7,0x5476ab89cdef3210)
  ],
  [
    ((0,1),(1,2),0,0x89ba6754cdfe2310),
    ((0,2),(1,3),2,0x546789bafecd2310),
    ((0,3),(1,2),0,0x6754cdfe89ba2310),
    ((0,4),(1,3),0,0x89ba6754cdfe2310),
    ((0,6),(1,3),6,0x5467cdfeba892310),
    ((0,7),(1,2),0,0x675489bacdfe2310),
    ((1,2),(1,2),2,0x89ba5467fecd2310),
    ((1,3),(2,4),2,0x89ba5467fecd2310),
    ((1,4),(1,2),4,0xba896754fecd2310),
    ((1,6),(1,2),6,0xba895467cdfe2310),
    ((1,7),(2,4),6,0xcdfe5467ba892310),
    ((2,3),(1,2),2,0x5467fecd89ba2310),
    ((2,4),(1,3),2,0x5467fecd89ba2310),
    ((2,6),(1,3),2,0x89ba5467fecd2310),
    ((2,7),(1,2),2,0x546789bafecd2310),
    ((3,4),(1,2),4,0x6754fecdba892310),
    ((3,6),(1,2),6,0x5467cdfeba892310),
    ((3,7),(2,4),2,0x546789bafecd2310),
    ((4,6),(1,3),6,0x5467ba89cdfe2310),
    ((4,7),(1,2),4,0x6754ba89fecd2310),
    ((6,7),(1,2),6,0x5467ba89cdfe2310)
  ],
  [
    ((0,1),(1,2),1,0x4567fedc89ab3210),
    ((0,2),(2,4),1,0x89ab4567fedc3210),
    ((0,3),(1,2),3,0x6745dcfe89ab3210),
    ((0,4),(2,4),1,0x456789abfedc3210),
    ((0,5),(1,2),5,0x4567dcfeab893210),
    ((0,7),(1,2),7,0x6745fedcab893210),
    ((1,2),(1,2),1,0x89ab4567fedc3210),
    ((1,3),(1,3),1,0x456789abfedc3210),
    ((1,4),(1,2),1,0x456789abfedc3210),
    ((1,5),(1,3),1,0x89ab4567fedc3210),
    ((1,7),(1,3),1,0x4567fedc89ab3210),
    ((2,3),(1,2),3,0x89ab6745dcfe3210),
    ((2,4),(2,4),5,0xdcfe4567ab893210),
    ((2,5),(1,2),5,0xab894567dcfe3210),
    ((2,7),(1,2),7,0xab896745fedc3210),
    ((3,4),(1,2),3,0x674589abdcfe3210),
    ((3,5),(1,3),5,0x4567dcfeab893210),
    ((3,7),(1,3),3,0x89ab6745dcfe3210),
    ((4,5),(1,2),5,0x4567ab89dcfe3210),
    ((4,7),(1,2),7,0x6745ab89fedc3210),
    ((5,7),(1,3),5,0x4567ab89dcfe3210)
  ],
  [
    ((0,1),(1,2),0,0x4576efdc89ba2310),
    ((0,2),(1,3),0,0x457689baefdc2310),
    ((0,3),(1,2),0,0x89ba4576efdc2310),
    ((0,4),(1,3),0,0x89ba4576efdc2310),
    ((0,5),(1,2),0,0x457689baefdc2310),
    ((0,6),(1,3),0,0x4576efdc89ba2310),
    ((1,2),(1,2),2,0x7645dcef89ba2310),
    ((1,3),(2,4),0,0x89ba4576efdc2310),
    ((1,4),(1,2),4,0x4576dcefba892310),
    ((1,5),(2,4),0,0x457689baefdc2310),
    ((1,6),(1,2),6,0x7645efdcba892310),
    ((2,3),(1,2),2,0x89ba7645dcef2310),
    ((2,4),(1,3),4,0x4576dcefba892310),
    ((2,5),(1,2),2,0x764589badcef2310),
    ((2,6),(1,3),2,0x89ba7645dcef2310),
    ((3,4),(1,2),4,0xba894576dcef2310),
    ((3,5),(2,4),4,0xdcef4576ba892310),
    ((3,6),(1,2),6,0xba897645efdc2310),
    ((4,5),(1,2),4,0x4576ba89dcef2310),
    ((4,6),(1,3),4,0x4576ba89dcef2310),
    ((5,6),(1,2),6,0x7645ba89efdc2310)
  ]]

def recipe (i k l : Fin 8) : Plan :=
  let xs := (book[i.val]?).getD []
  match xs.find? (fun e => decide (e.1 = (k,l))) with
  | some entry => entry.2
  | none => ((0,0),0,0)

abbrev Moves (k l : Fin 8) (q : PairPos) (n : ℕ) : Prop :=
  (Binary73.F2E1.Pull n k q.1 ∧ Binary73.F2E1.Pull n l q.2) ∨
  (Binary73.F2E1.Pull n l q.1 ∧ Binary73.F2E1.Pull n k q.2)

abbrev Law (i k l : Fin 8) (c : Plan) : Prop :=
  c.1 ∈ pairs ∧ Binary73.F2E6.Law i c.2.1 (1,c.2.2) ∧
    Binary73.F2E1.Pull c.2.2 i 0 ∧ Moves k l c.1 c.2.2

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

private def movesD (k l : Fin 8) (q : PairPos) (n : ℕ) : Decidable (Moves k l q n) := by
  unfold Moves
  refine orD ?_ ?_
  all_goals infer_instance

private def lawD (i k l : Fin 8) (c : Plan) : Decidable (Law i k l c) := by
  unfold Law
  exact andD (inferInstance : Decidable (c.1 ∈ pairs))
    (andD (linearD i c.2.1 (1,c.2.2))
      (andD (inferInstance : Decidable (Binary73.F2E1.Pull c.2.2 i 0))
        (movesD k l c.1 c.2.2)))

private def entryOK (i k l : Fin 8) : Bool :=
  if k < l ∧ k ≠ i ∧ l ≠ i then
    @decide _ (lawD i k l (recipe i k l))
  else true

abbrev Part (i : Fin 8) : Prop :=
  ∀ k l : Fin 8, k < l → k ≠ i → l ≠ i →
    Law i k l (recipe i k l)

private abbrev Flat (i : Fin 8) : Prop := ∀ k l : Fin 8, entryOK i k l = true

private theorem part_of_flat {i : Fin 8} (ok : Flat i) : Part i := by
  intro k l kl ki li
  have h := ok k l
  unfold entryOK at h
  rw [if_pos (show k < l ∧ k ≠ i ∧ l ≠ i from ⟨kl,ki,li⟩)] at h
  exact @of_decide_eq_true _ (lawD i k l (recipe i k l)) h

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

#check Binary73.F1E5.PairPos
#check Binary73.F1E5.pairs
#check Binary73.F1E5.Plan
#check Binary73.F1E5.book
#check Binary73.F1E5.recipe
#check Binary73.F1E5.Moves
#check Binary73.F1E5.Law
#check Binary73.F1E5.Part
#check Binary73.F1E5.book_checked

#print axioms Binary73.F1E5.PairPos
#print axioms Binary73.F1E5.pairs
#print axioms Binary73.F1E5.Plan
#print axioms Binary73.F1E5.book
#print axioms Binary73.F1E5.recipe
#print axioms Binary73.F1E5.Moves
#print axioms Binary73.F1E5.Law
#print axioms Binary73.F1E5.Part
#print axioms Binary73.F1E5.book_checked

end Binary73.F1E5

import Binary73.F3Trace94

namespace Binary73.F3T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open F3T4 (Entry baseline realEntry atK row_link)

theorem tau_zero (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (ht : tally tag .T = 0) :
    tagMask tag idx .T = 0 := by
  have n := (tag_count tag idx .T).trans ht
  exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 0 → t = 0) _ n

theorem weak_E (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (ht : tally tag .T = 0)
    (t : Fin 8) : tag (idx t) ≠ .F ↔ tag (idx t) = .E := by
  have nt : tag (idx t) ≠ .T := by
    intro eq
    have m : idx t ∈ Finset.univ.filter (fun i => tag i = .T) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    unfold tally at ht
    rw [Finset.card_eq_zero.mp ht] at m
    simp at m
  cases h : tag (idx t) <;> simp_all

/-- The actual five E indices, in the same ordering as the T mask. -/
def eSites (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter (fun t => tag (idx t) = .E)

theorem five_E (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (he : tally tag .E = 5) :
    (eSites tag idx).card = 5 := by
  unfold tally at he
  unfold eSites
  rw [Finset.card_filter] at he ⊢
  exact (idx.sum_comp (fun j => if tag j = .E then (1 : ℕ) else 0)).trans he

theorem change_signal (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (b : Fin 256)
    (t : Fin 8) :
    eSignal b (tagMask tag idx .F) (tagMask tag idx .T) t =
      baseline b (tagMask tag idx .F) t - (if tag (idx t) = .E then 8 * maskSigns b t else 0) := by
  simp only [eSignal,baseline,tag_on]
  cases tag (idx t) <;> norm_num <;> ring

/-- The opposite sign in the Walsh numerator turns -8 into +8.
    Summing over a finset counts every E coordinate exactly once. -/
theorem change_difference (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (b : Fin 256)
    (x : Fin 8) :
    numer (eSignal b (tagMask tag idx .F) (tagMask tag idx .T)) x / 4 =
      numer (baseline b (tagMask tag idx .F)) x / 4 +
        ∑ t ∈ eSites tag idx, 2 * maskSigns b t * FZero.chi x t := by
  have eq : numer (eSignal b (tagMask tag idx .F) (tagMask tag idx .T)) x =
      numer (baseline b (tagMask tag idx .F)) x +
        4 * (∑ t ∈ eSites tag idx, 2 * maskSigns b t * FZero.chi x t) := by
    rw [numer_as_sum,numer_as_sum]
    have splitTerm (t : Fin 8) :
        eSignal b (tagMask tag idx .F) (tagMask tag idx .T) t * FZero.chi x t =
          baseline b (tagMask tag idx .F) t * FZero.chi x t -
          (if tag (idx t) = .E then 4 * (2 * maskSigns b t * FZero.chi x t) else 0) := by
      rw [change_signal tag idx b]
      by_cases ht : tag (idx t) = .E <;> simp [ht] <;> ring
    simp_rw [splitTerm]
    rw [Finset.sum_sub_distrib,eSites,Finset.mul_sum,Finset.sum_filter]
    ring
  omega

def q0 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,0,[3,1,0,1,0,1,0],0,[0,0,1,4,3,1,0,1,3,1,0,1,1,3,1,0]⟩
def q1 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,192,[3,1,0,1,0,1,0],0,[0,0,1,4,3,1,0,1,3,1,0,1,1,3,1,0]⟩
def q2 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,160,[1,1,4,1,1,0,4],0,[0,3,0,1,0,0,4,2,1,2,2,1,2,0,0,2]⟩
def q3 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,204,[1,1,4,1,1,0,4],0,[0,3,0,1,0,0,4,2,1,2,2,1,2,0,0,2]⟩
def q4 : Entry := ⟨[2,0,0,0,3,0,1,0,0,0,0,0,1,0,0,1],[3,1,2,3,3,2,2],160,19,160,0,[1,3,0,1,1,0,0],0,[0,0,4,2,0,3,0,1,3,1,1,3,0,1,1,0]⟩
def q5 : Entry := ⟨[2,0,0,0,3,0,1,0,0,0,0,0,1,0,0,1],[3,1,2,3,3,2,2],160,19,160,160,[1,3,0,1,1,0,0],0,[0,0,4,2,0,3,0,1,3,1,1,3,0,1,1,0]⟩
def q6 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,96,0,[1,0,3,1,1,0,0],0,[0,0,1,2,0,3,3,1,3,1,1,0,0,1,1,3]⟩
def q7 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,96,96,[1,0,3,1,1,0,0],0,[0,0,1,2,0,3,3,1,3,1,1,0,0,1,1,3]⟩
def q8 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,96,172,[1,0,3,1,1,0,0],0,[0,0,1,2,0,3,3,1,3,1,1,0,0,1,1,3]⟩
def q9 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,96,204,[1,0,3,1,1,0,0],0,[0,0,1,2,0,3,3,1,3,1,1,0,0,1,1,3]⟩
def q10 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,172,0,[1,2,1,1,1,2,4],0,[0,3,3,1,0,0,1,2,0,1,1,3,3,1,1,0]⟩
def q11 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,172,96,[1,2,1,1,1,2,4],0,[0,3,3,1,0,0,1,2,0,1,1,3,3,1,1,0]⟩
def q12 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,172,172,[1,2,1,1,1,2,4],0,[0,3,3,1,0,0,1,2,0,1,1,3,3,1,1,0]⟩
def q13 : Entry := ⟨[2,0,1,0,3,0,0,0,0,0,0,1,1,0,0,0],[3,2,1,3,3,2,2],96,19,172,204,[1,2,1,1,1,2,4],0,[0,3,3,1,0,0,1,2,0,1,1,3,3,1,1,0]⟩
def q14 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,80,[1,1,4,1,1,0,4],0,[0,3,1,0,0,0,2,4,1,2,1,2,2,0,2,0]⟩
def q15 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,204,[1,1,4,1,1,0,4],0,[0,3,1,0,0,0,2,4,1,2,1,2,2,0,2,0]⟩
def q16 : Entry := ⟨[2,0,0,0,3,0,0,1,0,0,0,0,1,0,1,0],[3,1,2,3,3,2,2],80,35,80,0,[1,3,0,1,1,0,0],0,[0,0,2,4,0,3,1,0,3,1,3,1,0,1,0,1]⟩
def q17 : Entry := ⟨[2,0,0,0,3,0,0,1,0,0,0,0,1,0,1,0],[3,1,2,3,3,2,2],80,35,80,80,[1,3,0,1,1,0,0],0,[0,0,2,4,0,3,1,0,3,1,3,1,0,1,0,1]⟩
def q18 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,92,0,[1,2,1,1,1,2,4],0,[0,3,1,3,0,0,2,1,0,1,3,1,3,1,0,1]⟩
def q19 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,92,92,[1,2,1,1,1,2,4],0,[0,3,1,3,0,0,2,1,0,1,3,1,3,1,0,1]⟩
def q20 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,92,144,[1,2,1,1,1,2,4],0,[0,3,1,3,0,0,2,1,0,1,3,1,3,1,0,1]⟩
def q21 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,92,204,[1,2,1,1,1,2,4],0,[0,3,1,3,0,0,2,1,0,1,3,1,3,1,0,1]⟩
def q22 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,144,0,[1,0,3,1,1,0,0],0,[0,0,2,1,0,3,1,3,3,1,0,1,0,1,3,1]⟩
def q23 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,144,92,[1,0,3,1,1,0,0],0,[0,0,2,1,0,3,1,3,3,1,0,1,0,1,3,1]⟩
def q24 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,144,144,[1,0,3,1,1,0,0],0,[0,0,2,1,0,3,1,3,3,1,0,1,0,1,3,1]⟩
def q25 : Entry := ⟨[2,0,0,1,3,0,0,0,0,0,1,0,1,0,0,0],[3,2,1,3,3,2,2],144,35,144,204,[1,0,3,1,1,0,0],0,[0,0,2,1,0,3,1,3,3,1,0,1,0,1,3,1]⟩

def survivors : List Entry := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25]

def checkTrial (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) (s : Fin 8 → ℤ) (t : Fin 256) : Bool :=
  match tryTau b strong s t with
  | none => true
  | some ke => decide (Entry.mk kf (List.ofFn nf) a strong b d (List.ofFn ns) t ke ∈ survivors)

def checkPair (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => checkTrial kf nf a b d strong ns s 0

def checkKey (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256) : Bool :=
  let ds := domainBits nf (maskAt a b d)
  emptySlot ds || (eVectors ds).all (checkPair kf nf a b d strong)

def runList (kf : List ℕ) (b d : Fin 256) (ns : List ℕ) (a strong : Fin 256) : Bool :=
  match decodeSeven ns with
  | none => false
  | some nf => checkKey kf nf a b d strong

def runKey (kf : List ℕ) (b d : Fin 256) (q : Key) : Bool := runList kf b d q.1 q.2.1 q.2.2

def checkAt (r : Fin 20) (b d : Fin 32) := runKey (atK r) (atMask b) (atMask d) (atRow r)
def All350 : Prop := ∀ r b d, checkAt r b d = true

#check tau_zero
#check weak_E
#check five_E
#check change_signal
#check change_difference
#print axioms tau_zero
#print axioms weak_E
#print axioms five_E
#print axioms change_signal
#print axioms change_difference

end Binary73.F3T0

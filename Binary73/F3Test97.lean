import Binary73.F3Trace94

namespace Binary73.F3T1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open F3T4 (Entry baseline realEntry atK row_link)

theorem unique_T (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (he : tally tag .T = 1) :
    ∃ i : Fin 8, ∀ t, tag (idx t) = .T ↔ t = i := by
  unfold tally at he
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp he
  refine ⟨idx.symm j, fun t => ?_⟩
  have m : idx t ∈ Finset.univ.filter (fun a => tag a = .T) ↔ idx t = j := by
    rw [hj,Finset.mem_singleton]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at m
  rw [m]
  constructor
  · intro h
    exact idx.injective (h.trans (idx.apply_symm_apply j).symm)
  · intro h
    rw [h,idx.apply_symm_apply]

/-- The actual four E indices, in the same ordering as the T mask. -/
def eSites (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter (fun t => tag (idx t) = .E)

theorem four_E (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (he : tally tag .E = 4) :
    (eSites tag idx).card = 4 := by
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

/- These lists are only a speedup. Each coverage check includes all
   256 masks. Outside the three tabulated strong masks use the definition. -/
def oneMasks (s : Fin 256) : List (Fin 256) :=
  if s = 21 then [2,8,32,64,128] else
  if s = 19 then [4,8,32,64,128] else
  if s = 35 then [4,8,16,64,128] else
    (List.finRange 256).filter fun u => decide (countBits 8 u.val = 1 ∧ apart s u)

theorem one_cover (s u : Fin 256) (n : countBits 8 u.val = 1) (dis : apart s u) :
    u ∈ oneMasks s := by
  by_cases h : s = 21
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 1 → apart 21 t →
      t ∈ oneMasks 21) u n dis
  by_cases j : s = 19
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 1 → apart 19 t →
      t ∈ oneMasks 19) u n dis
  by_cases l : s = 35
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 1 → apart 35 t →
      t ∈ oneMasks 35) u n dis
  rw [oneMasks,if_neg h,if_neg j,if_neg l]
  exact List.mem_filter.mpr ⟨List.mem_finRange u,decide_eq_true ⟨n,dis⟩⟩

theorem five_each : ∀ s ∈ ([21,19,35] : List (Fin 256)),
    (oneMasks s).length = 5 ∧ (oneMasks s).Nodup := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

def q0 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,0,0,[2,2,0,2,0,2,0],64,[1,0,1,6,2,1,1,0,2,1,1,0,1,2,0,1]⟩
def q1 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,0,0,[2,2,4,2,4,2,4],128,[4,3,0,1,1,0,0,3,1,0,0,3,0,1,3,0]⟩
def q2 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,0,192,[2,2,0,2,0,2,0],64,[1,0,1,6,2,1,1,0,2,1,1,0,1,2,0,1]⟩
def q3 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,0,192,[2,2,4,2,4,2,4],128,[4,3,0,1,1,0,0,3,1,0,0,3,0,1,3,0]⟩
def q4 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,0,0,[2,0,4,2,0,0,4],8,[2,1,0,1,1,0,2,5,0,3,1,0,3,0,0,1]⟩
def q5 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,0,12,[2,0,4,2,0,0,4],8,[2,1,0,1,1,0,2,5,0,3,1,0,3,0,0,1]⟩
def q6 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,0,192,[2,0,4,2,0,0,4],8,[2,1,0,1,1,0,2,5,0,3,1,0,3,0,0,1]⟩
def q7 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,0,204,[2,0,4,2,0,0,4],8,[2,1,0,1,1,0,2,5,0,3,1,0,3,0,0,1]⟩
def q8 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,204,0,[2,2,0,2,0,2,0],8,[1,0,2,5,2,1,0,1,3,0,0,1,0,3,1,0]⟩
def q9 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,204,12,[2,2,0,2,0,2,0],8,[1,0,2,5,2,1,0,1,3,0,0,1,0,3,1,0]⟩
def q10 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,204,192,[2,2,0,2,0,2,0],8,[1,0,2,5,2,1,0,1,3,0,0,1,0,3,1,0]⟩
def q11 : Entry := ⟨[1,0,0,0,3,0,2,0,0,1,0,0,1,0,0,0],[3,1,2,3,2,1,2],166,21,204,204,[2,2,0,2,0,2,0],8,[1,0,2,5,2,1,0,1,3,0,0,1,0,3,1,0]⟩
def q12 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,0,0,[2,2,0,0,4,0,4],32,[2,1,0,1,0,3,1,0,1,0,2,5,3,0,0,1]⟩
def q13 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,0,48,[2,2,0,0,4,0,4],32,[2,1,0,1,0,3,1,0,1,0,2,5,3,0,0,1]⟩
def q14 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,0,192,[2,2,0,0,4,0,4],32,[2,1,0,1,0,3,1,0,1,0,2,5,3,0,0,1]⟩
def q15 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,0,240,[2,2,0,0,4,0,4],32,[2,1,0,1,0,3,1,0,1,0,2,5,3,0,0,1]⟩
def q16 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,240,0,[2,2,0,2,0,2,0],32,[1,0,2,5,3,0,0,1,2,1,0,1,0,3,1,0]⟩
def q17 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,240,48,[2,2,0,2,0,2,0],32,[1,0,2,5,3,0,0,1,2,1,0,1,0,3,1,0]⟩
def q18 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,240,192,[2,2,0,2,0,2,0],32,[1,0,2,5,3,0,0,1,2,1,0,1,0,3,1,0]⟩
def q19 : Entry := ⟨[1,0,0,0,0,1,0,0,3,0,2,0,1,0,0,0],[3,3,2,1,2,1,2],154,21,240,240,[2,2,0,2,0,2,0],32,[1,0,2,5,3,0,0,1,2,1,0,1,0,3,1,0]⟩
def q20 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,0,0,[2,0,4,0,4,2,0],2,[2,1,0,1,0,3,1,0,0,3,1,0,0,1,5,2]⟩
def q21 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,0,60,[2,0,4,0,4,2,0],2,[2,1,0,1,0,3,1,0,0,3,1,0,0,1,5,2]⟩
def q22 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,0,192,[2,0,4,0,4,2,0],2,[2,1,0,1,0,3,1,0,0,3,1,0,0,1,5,2]⟩
def q23 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,0,252,[2,0,4,0,4,2,0],2,[2,1,0,1,0,3,1,0,0,3,1,0,0,1,5,2]⟩
def q24 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,60,0,[2,2,0,2,0,2,0],2,[0,1,5,2,0,3,1,0,0,3,1,0,2,1,0,1]⟩
def q25 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,60,60,[2,2,0,2,0,2,0],2,[0,1,5,2,0,3,1,0,0,3,1,0,2,1,0,1]⟩
def q26 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,60,192,[2,2,0,2,0,2,0],2,[0,1,5,2,0,3,1,0,0,3,1,0,2,1,0,1]⟩
def q27 : Entry := ⟨[0,1,0,0,1,0,0,0,1,0,0,0,3,0,2,0],[3,1,2,1,2,3,2],86,21,60,252,[2,2,0,2,0,2,0],2,[0,1,5,2,0,3,1,0,0,3,1,0,2,1,0,1]⟩
def q28 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,160,[1,1,0,1,1,0,4],8,[0,1,0,3,0,2,4,0,1,0,2,3,2,2,0,0]⟩
def q29 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,160,[1,1,4,1,1,0,0],8,[0,1,0,3,0,2,4,0,3,2,0,1,0,0,2,2]⟩
def q30 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,204,[1,1,0,1,1,0,4],8,[0,1,0,3,0,2,4,0,1,0,2,3,2,2,0,0]⟩
def q31 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,204,[1,1,4,1,1,0,0],8,[0,1,0,3,0,2,4,0,3,2,0,1,0,0,2,2]⟩
def q32 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,80,[1,1,0,1,1,0,4],4,[0,1,3,0,0,2,0,4,1,0,3,2,2,2,0,0]⟩
def q33 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,80,[1,1,4,1,1,0,0],4,[0,1,3,0,0,2,0,4,3,2,1,0,0,0,2,2]⟩
def q34 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,204,[1,1,0,1,1,0,4],4,[0,1,3,0,0,2,0,4,1,0,3,2,2,2,0,0]⟩
def q35 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,204,[1,1,4,1,1,0,0],4,[0,1,3,0,0,2,0,4,3,2,1,0,0,0,2,2]⟩

def survivors : List Entry := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35]

def checkTrial (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) (s : Fin 8 → ℤ) (t : Fin 256) : Bool :=
  match tryTau b strong s t with
  | none => true
  | some ke => decide (Entry.mk kf (List.ofFn nf) a strong b d (List.ofFn ns) t ke ∈ survivors)

def checkPair (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => (oneMasks strong).all (checkTrial kf nf a b d strong ns s)

def checkKey (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256) : Bool :=
  let ds := domainBits nf (maskAt a b d)
  emptySlot ds || (eVectors ds).all (checkPair kf nf a b d strong)

def runList (kf : List ℕ) (b d : Fin 256) (ns : List ℕ) (a strong : Fin 256) : Bool :=
  match decodeSeven ns with
  | none => false
  | some nf => checkKey kf nf a b d strong

def runKey (kf : List ℕ) (b d : Fin 256) (q : Key) : Bool := runList kf b d q.1 q.2.1 q.2.2

def checkAt (r : Fin 20) (b d : Fin 32) := runKey (atK r) (atMask b) (atMask d) (atRow r)
def All341 : Prop := ∀ r b d, checkAt r b d = true



#check unique_T
#check four_E
#check change_signal
#check change_difference
#check one_cover
#check five_each
#print axioms unique_T
#print axioms four_E
#print axioms change_signal
#print axioms change_difference
#print axioms one_cover
#print axioms five_each

end Binary73.F3T1

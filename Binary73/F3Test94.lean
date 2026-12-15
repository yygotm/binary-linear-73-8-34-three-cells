import Binary73.F3Trace93

namespace Binary73.F3T4
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/- The hypothetical base uses coefficient +5 at every weak position.
   No membership of that base in any leaf is required. -/
def baseline (b strong : Fin 256) (t : Fin 8) : ℤ :=
  maskSigns b t * (if flag strong t = 1 then 1 else 5)

theorem unique_E (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (he : tally tag .E = 1) :
    ∃ i : Fin 8, ∀ t, tag (idx t) = .E ↔ t = i := by
  unfold tally at he
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp he
  refine ⟨idx.symm j, fun t => ?_⟩
  have m : idx t ∈ Finset.univ.filter (fun a => tag a = .E) ↔ idx t = j := by
    rw [hj,Finset.mem_singleton]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at m
  rw [m]
  constructor
  · intro h
    exact idx.injective (h.trans (idx.apply_symm_apply j).symm)
  · intro h
    rw [h,idx.apply_symm_apply]

theorem change_signal (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (b : Fin 256)
    (i : Fin 8) (hi : ∀ t, tag (idx t) = .E ↔ t = i) (t : Fin 8) :
    eSignal b (tagMask tag idx .F) (tagMask tag idx .T) t =
      baseline b (tagMask tag idx .F) t - (if t = i then 8 * maskSigns b t else 0) := by
  simp only [eSignal,baseline,tag_on,← hi t]
  cases tag (idx t) <;> norm_num <;> ring

/-- With the order chi(x,i), subtracting eight in the signal
    adds eight in the numerator. The divisor of invertDiff is four. -/
theorem change_difference (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (b : Fin 256)
    (i : Fin 8) (hi : ∀ t, tag (idx t) = .E ↔ t = i) (x : Fin 8) :
    numer (eSignal b (tagMask tag idx .F) (tagMask tag idx .T)) x / 4 =
      numer (baseline b (tagMask tag idx .F)) x / 4 + 2 * maskSigns b i * FZero.chi x i := by
  have eq : numer (eSignal b (tagMask tag idx .F) (tagMask tag idx .T)) x =
      numer (baseline b (tagMask tag idx .F)) x + 4 * (2 * maskSigns b i * FZero.chi x i) := by
    rw [numer_as_sum,numer_as_sum]
    have splitTerm (t : Fin 8) :
        eSignal b (tagMask tag idx .F) (tagMask tag idx .T) t * FZero.chi x t =
          baseline b (tagMask tag idx .F) t * FZero.chi x t -
          (if t = i then 8 * maskSigns b t * FZero.chi x t else 0) := by
      rw [change_signal tag idx b i hi t,sub_mul]
      split <;> simp
    simp_rw [splitTerm]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  omega

/- These lists are only a speedup. Each coverage check includes all
   256 masks. Outside the three tabulated strong masks use the definition. -/
def fourMasks (s : Fin 256) : List (Fin 256) :=
  if s = 21 then [232,226,202,170,106] else
  if s = 19 then [232,228,204,172,108] else
  if s = 35 then [216,212,204,156,92] else
    (List.finRange 256).filter fun u => decide (countBits 8 u.val = 4 ∧ apart s u)

theorem four_cover (s u : Fin 256) (n : countBits 8 u.val = 4) (dis : apart s u) :
    u ∈ fourMasks s := by
  by_cases h : s = 21
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 4 → apart 21 t →
      t ∈ fourMasks 21) u n dis
  by_cases j : s = 19
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 4 → apart 19 t →
      t ∈ fourMasks 19) u n dis
  by_cases l : s = 35
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 4 → apart 35 t →
      t ∈ fourMasks 35) u n dis
  rw [fourMasks,if_neg h,if_neg j,if_neg l]
  exact List.mem_filter.mpr ⟨List.mem_finRange u,decide_eq_true ⟨n,dis⟩⟩

/- The record keeps the full f row, both count vectors in order and C.
   The two candidate records must not be identified by their e rows. -/
def f0 : List ℕ := [3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0]
def e0 : List ℕ := [1,6,1,0,0,1,3,0,0,1,3,0,1,0,0,3]
def nf0 : Fin 7 → ℕ := ![3,3,2,3,2,3,2]
def ne0 : Fin 7 → ℕ := ![2,2,4,2,4,2,4]

structure Entry where
  kf : List ℕ
  nf : List ℕ
  a : Fin 256
  strong : Fin 256
  b : Fin 256
  d : Fin 256
  ns : List ℕ
  tau : Fin 256
  ke : List ℕ
  deriving DecidableEq

def entryAt (d : Fin 256) : Entry :=
  ⟨f0,List.ofFn nf0,106,21,0,d,List.ofFn ne0,106,e0⟩

def survivors : List Entry := [entryAt 0,entryAt 192]

def checkTrial (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) (s : Fin 8 → ℤ) (t : Fin 256) : Bool :=
  match tryTau b strong s t with
  | none => true
  | some ke => decide (Entry.mk kf (List.ofFn nf) a strong b d (List.ofFn ns) t ke ∈ survivors)

def checkPair (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => (fourMasks strong).all (checkTrial kf nf a b d strong ns s)

def checkKey (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256) : Bool :=
  let ds := domainBits nf (maskAt a b d)
  emptySlot ds || (eVectors ds).all (checkPair kf nf a b d strong)

def runList (kf : List ℕ) (b d : Fin 256) (ns : List ℕ) (a strong : Fin 256) : Bool :=
  match decodeSeven ns with
  | none => false
  | some nf => checkKey kf nf a b d strong

def runKey (kf : List ℕ) (b d : Fin 256) (q : Key) : Bool := runList kf b d q.1 q.2.1 q.2.2

def atK (i : Fin 20) := atIndex f_rows.dedup distinct_rows i

theorem row_link : ∀ r : Fin 20, atRow r = keyOf (atK r) := by decide +kernel

def checkAt (r : Fin 20) (b d : Fin 32) := runKey (atK r) (atMask b) (atMask d) (atRow r)
def All314 : Prop := ∀ r b d, checkAt r b d = true

#check unique_E
#check change_signal
#check change_difference
#check four_cover
#check row_link
#print axioms unique_E
#print axioms change_signal
#print axioms change_difference
#print axioms four_cover
#print axioms row_link

end Binary73.F3T4

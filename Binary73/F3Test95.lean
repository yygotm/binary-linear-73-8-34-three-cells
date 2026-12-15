import Binary73.F3Trace94

namespace Binary73.F3T3
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F3T4 (Entry baseline realEntry atK row_link)

theorem two_E (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (he : tally tag .E = 2) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ t, tag (idx t) = .E ↔ t = i ∨ t = j := by
  unfold tally at he
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp he
  refine ⟨idx.symm u,idx.symm v,fun h => ne (idx.symm.injective h),fun t => ?_⟩
  have m : idx t ∈ Finset.univ.filter (fun a => tag a = .E) ↔ idx t = u ∨ idx t = v := by
    rw [eq,Finset.mem_insert,Finset.mem_singleton]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at m
  have inv (a : Fin 8) : idx t = a ↔ t = idx.symm a := by
    constructor
    · intro h
      exact idx.injective (h.trans (idx.apply_symm_apply a).symm)
    · intro h
      rw [h,idx.apply_symm_apply]
  rw [m,inv u,inv v]

theorem change_signal (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (b : Fin 256)
    (i j : Fin 8) (ne : i ≠ j) (hi : ∀ t, tag (idx t) = .E ↔ t = i ∨ t = j) (t : Fin 8) :
    eSignal b (tagMask tag idx .F) (tagMask tag idx .T) t =
      baseline b (tagMask tag idx .F) t - (if t = i then 8 * maskSigns b t else 0)
        - (if t = j then 8 * maskSigns b t else 0) := by
  simp only [eSignal,baseline,tag_on]
  by_cases ti : t = i
  · have tj : t ≠ j := fun h => ne (ti.symm.trans h)
    rw [(hi t).mpr (Or.inl ti),if_pos ti,if_neg tj]
    norm_num <;> ring
  rw [if_neg ti]
  by_cases tj : t = j
  · rw [(hi t).mpr (Or.inr tj),if_pos tj]
    norm_num <;> ring
  rw [if_neg tj]
  have ht : tag (idx t) ≠ .E := fun h => Or.elim ((hi t).mp h) ti tj
  generalize hx : tag (idx t) = k at ht ⊢
  cases k <;> first | exact (ht rfl).elim | (norm_num <;> ring)

/-- Each weak site changed from T to E subtracts 8 times its sign
    in the signal. The negative Walsh transform divides by four. -/
theorem change_difference (tag : Fin 8 → Kind) (idx : Fin 8 ≃ Fin 8) (b : Fin 256)
    (i j : Fin 8) (ne : i ≠ j) (hi : ∀ t, tag (idx t) = .E ↔ t = i ∨ t = j) (x : Fin 8) :
    numer (eSignal b (tagMask tag idx .F) (tagMask tag idx .T)) x / 4 =
      numer (baseline b (tagMask tag idx .F)) x / 4 +
        2 * maskSigns b i * FZero.chi x i + 2 * maskSigns b j * FZero.chi x j := by
  have eq : numer (eSignal b (tagMask tag idx .F) (tagMask tag idx .T)) x =
      numer (baseline b (tagMask tag idx .F)) x + 4 * (2 * maskSigns b i * FZero.chi x i) +
        4 * (2 * maskSigns b j * FZero.chi x j) := by
    rw [numer_as_sum,numer_as_sum]
    have splitTerm (t : Fin 8) :
        eSignal b (tagMask tag idx .F) (tagMask tag idx .T) t * FZero.chi x t =
          baseline b (tagMask tag idx .F) t * FZero.chi x t -
          (if t = i then 8 * maskSigns b t * FZero.chi x t else 0) -
          (if t = j then 8 * maskSigns b t * FZero.chi x t else 0) := by
      rw [change_signal tag idx b i j ne hi t,sub_mul,sub_mul]
      split_ifs <;> simp
    simp_rw [splitTerm]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  omega

/- These lists are only a speedup. Each coverage check includes all
   256 masks. Outside the three tabulated strong masks use the definition. -/
def threeMasks (s : Fin 256) : List (Fin 256) :=
  if s = 21 then [224,200,168,104,194,162,98,138,74,42] else
  if s = 19 then [224,200,168,104,196,164,100,140,76,44] else
  if s = 35 then [208,200,152,88,196,148,84,140,76,28] else
    (List.finRange 256).filter fun u => decide (countBits 8 u.val = 3 ∧ apart s u)

theorem three_cover (s u : Fin 256) (n : countBits 8 u.val = 3) (dis : apart s u) :
    u ∈ threeMasks s := by
  by_cases h : s = 21
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 3 → apart 21 t →
      t ∈ threeMasks 21) u n dis
  by_cases j : s = 19
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 3 → apart 19 t →
      t ∈ threeMasks 19) u n dis
  by_cases l : s = 35
  · subst s
    exact (by decide +kernel : ∀ t : Fin 256, countBits 8 t.val = 3 → apart 35 t →
      t ∈ threeMasks 35) u n dis
  rw [threeMasks,if_neg h,if_neg j,if_neg l]
  exact List.mem_filter.mpr ⟨List.mem_finRange u,decide_eq_true ⟨n,dis⟩⟩

theorem ten_each : ∀ s ∈ ([21,19,35] : List (Fin 256)),
    (threeMasks s).length = 10 ∧ (threeMasks s).Nodup := by
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

def q0 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,0,[3,1,0,1,4,1,4],224,[3,1,0,1,0,4,1,0,0,0,1,4,4,0,0,1]⟩
def q1 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,0,[3,1,4,1,0,1,4],200,[3,1,0,1,0,0,1,4,0,4,1,0,4,0,0,1]⟩
def q2 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,0,[3,1,4,1,4,1,0],194,[3,1,0,1,0,4,1,0,0,4,1,0,0,0,4,1]⟩
def q3 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,192,[3,1,0,1,4,1,4],224,[3,1,0,1,0,4,1,0,0,0,1,4,4,0,0,1]⟩
def q4 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,192,[3,1,4,1,0,1,4],200,[3,1,0,1,0,0,1,4,0,4,1,0,4,0,0,1]⟩
def q5 : Entry := ⟨[3,0,2,0,1,0,0,0,1,0,0,0,0,1,0,0],[3,3,2,3,2,3,2],106,21,192,192,[3,1,4,1,4,1,0],194,[3,1,0,1,0,4,1,0,0,4,1,0,0,0,4,1]⟩
def q6 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,160,[1,1,0,1,1,0,4],164,[0,1,2,1,2,0,0,4,1,0,4,1,0,4,0,0]⟩
def q7 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,160,[1,1,4,1,1,0,0],224,[0,1,2,1,2,0,0,4,1,4,0,1,0,0,4,0]⟩
def q8 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,204,[1,1,0,1,1,0,4],164,[0,1,2,1,2,0,0,4,1,0,4,1,0,4,0,0]⟩
def q9 : Entry := ⟨[3,0,1,0,2,0,0,0,1,0,0,1,0,0,0,0],[3,3,2,3,3,2,2],108,19,108,204,[1,1,4,1,1,0,0],224,[0,1,2,1,2,0,0,4,1,4,0,1,0,0,4,0]⟩
def q10 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,96,0,[1,2,3,1,1,2,0],100,[2,0,1,4,0,1,1,1,0,4,0,1,1,0,4,0]⟩
def q11 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,96,96,[1,2,3,1,1,2,0],100,[2,0,1,4,0,1,1,1,0,4,0,1,1,0,4,0]⟩
def q12 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,96,172,[1,2,3,1,1,2,0],100,[2,0,1,4,0,1,1,1,0,4,0,1,1,0,4,0]⟩
def q13 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,96,204,[1,2,3,1,1,2,0],100,[2,0,1,4,0,1,1,1,0,4,0,1,1,0,4,0]⟩
def q14 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,172,0,[1,0,1,1,1,0,4],100,[0,1,1,1,2,0,1,4,1,0,4,0,0,4,0,1]⟩
def q15 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,172,96,[1,0,1,1,1,0,4],100,[0,1,1,1,2,0,1,4,1,0,4,0,0,4,0,1]⟩
def q16 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,172,172,[1,0,1,1,1,0,4],100,[0,1,1,1,2,0,1,4,1,0,4,0,0,4,0,1]⟩
def q17 : Entry := ⟨[3,0,0,0,2,0,1,0,1,0,0,0,0,0,0,1],[3,2,3,3,3,2,2],172,19,172,204,[1,0,1,1,1,0,4],100,[0,1,1,1,2,0,1,4,1,0,4,0,0,4,0,1]⟩
def q18 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,80,[1,1,0,1,1,0,4],88,[0,1,1,2,2,0,4,0,1,0,1,4,0,4,0,0]⟩
def q19 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,80,[1,1,4,1,1,0,0],208,[0,1,1,2,2,0,4,0,1,4,1,0,0,0,0,4]⟩
def q20 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,204,[1,1,0,1,1,0,4],88,[0,1,1,2,2,0,4,0,1,0,1,4,0,4,0,0]⟩
def q21 : Entry := ⟨[3,0,0,1,2,0,0,0,1,0,1,0,0,0,0,0],[3,3,2,3,3,2,2],156,35,156,204,[1,1,4,1,1,0,0],208,[0,1,1,2,2,0,4,0,1,4,1,0,0,0,0,4]⟩
def q22 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,92,0,[1,0,1,1,1,0,4],152,[0,1,1,1,2,0,4,1,1,0,0,4,0,4,1,0]⟩
def q23 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,92,92,[1,0,1,1,1,0,4],152,[0,1,1,1,2,0,4,1,1,0,0,4,0,4,1,0]⟩
def q24 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,92,144,[1,0,1,1,1,0,4],152,[0,1,1,1,2,0,4,1,1,0,0,4,0,4,1,0]⟩
def q25 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,92,204,[1,0,1,1,1,0,4],152,[0,1,1,1,2,0,4,1,1,0,0,4,0,4,1,0]⟩
def q26 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,144,0,[1,2,3,1,1,2,0],152,[2,0,4,1,0,1,1,1,0,4,1,0,1,0,0,4]⟩
def q27 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,144,92,[1,2,3,1,1,2,0],152,[2,0,4,1,0,1,1,1,0,4,1,0,1,0,0,4]⟩
def q28 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,144,144,[1,2,3,1,1,2,0],152,[2,0,4,1,0,1,1,1,0,4,1,0,1,0,0,4]⟩
def q29 : Entry := ⟨[3,0,0,0,2,0,0,1,1,0,0,0,0,0,1,0],[3,2,3,3,3,2,2],92,35,144,204,[1,2,3,1,1,2,0],152,[2,0,4,1,0,1,1,1,0,4,1,0,1,0,0,4]⟩

def survivors : List Entry := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29]

def checkTrial (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) (s : Fin 8 → ℤ) (t : Fin 256) : Bool :=
  match tryTau b strong s t with
  | none => true
  | some ke => decide (Entry.mk kf (List.ofFn nf) a strong b d (List.ofFn ns) t ke ∈ survivors)

def checkPair (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256)
    (ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => (threeMasks strong).all (checkTrial kf nf a b d strong ns s)

def checkKey (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256) : Bool :=
  let ds := domainBits nf (maskAt a b d)
  emptySlot ds || (eVectors ds).all (checkPair kf nf a b d strong)

def runList (kf : List ℕ) (b d : Fin 256) (ns : List ℕ) (a strong : Fin 256) : Bool :=
  match decodeSeven ns with
  | none => false
  | some nf => checkKey kf nf a b d strong

def runKey (kf : List ℕ) (b d : Fin 256) (q : Key) : Bool := runList kf b d q.1 q.2.1 q.2.2

def checkAt (r : Fin 20) (b d : Fin 32) := runKey (atK r) (atMask b) (atMask d) (atRow r)
def All323 : Prop := ∀ r b d, checkAt r b d = true


#check two_E
#check change_signal
#check change_difference
#check three_cover
#check ten_each
#print axioms two_E
#print axioms change_signal
#print axioms change_difference
#print axioms three_cover
#print axioms ten_each

end Binary73.F3T3

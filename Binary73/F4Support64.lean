import Binary73.F4Hits63
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace Binary73.F4Support64
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Rank62 F4Hits63
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- Distinct values. Occurrence indices are retained separately in pts. -/
def suppPts {ι : Type} [Fintype ι] (u : ι → Word 4) : Finset (Word 4) :=
  Finset.univ.image u

def freq (pts : Fin 8 → Word 4) (x : Word 4) : ℕ :=
  (Finset.univ.filter fun t => pts t = x).card

def singlePts (pts : Fin 8 → Word 4) := (isolated (affineEval pts)).image pts
def restPts (pts : Fin 8 → Word 4) := suppPts (keptPoints pts)

/-- Each distinct point contributes its multiplicity exactly once. -/
def supportProfile (pts : Fin 8 → Word 4) : Multiset ℕ := (suppPts pts).val.map (freq pts)

def FiveShapes (pts : Fin 8 → Word 4) : Prop :=
  supportProfile pts = ↑([4,1,1,1,1] : List ℕ) ∨
  supportProfile pts = ↑([3,3,1,1] : List ℕ) ∨
  supportProfile pts = ↑([4,2,1,1] : List ℕ) ∨
  supportProfile pts = ↑([5,2,1] : List ℕ) ∨
  supportProfile pts = ↑([4,3,1] : List ℕ)

private theorem mem_supp {ι : Type} [Fintype ι] (u : ι → Word 4) (x : Word 4) :
    x ∈ suppPts u ↔ ∃ i, u i = x := by
  simp [suppPts]

private theorem range_supp {ι : Type} [Fintype ι] (u : ι → Word 4) :
    Set.range (fun x : ↥(suppPts u) => x.val) = Set.range u := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (mem_supp u y.val).mp y.property
  · intro hx
    exact ⟨⟨x,(mem_supp u x).mpr hx⟩,rfl⟩

/-- Over F₂ the bounds d+1 and 2^d coincide for d = 0,1. -/
private theorem small_support {ι : Type} [Fintype ι] (u : ι → Word 4) (base : ι)
    (small : affDim u ≤ 1) : (suppPts u).card = affDim u + 1 := by
  letI : Nonempty ↥(suppPts u) := ⟨⟨u base,(mem_supp u _).mpr ⟨base,rfl⟩⟩⟩
  have lo := finrank_vectorSpan_range_add_one_le F (fun x : ↥(suppPts u) => x.val)
  rw [range_supp u, Fintype.card_coe] at lo
  change affDim u + 1 ≤ (suppPts u).card at lo
  let W := vectorSpan F (Set.range u)
  let shift (x : ↥(suppPts u)) : W :=
    ⟨x.val - u base, vsub_mem_vectorSpan F
      (show x.val ∈ Set.range u from (mem_supp u _).mp x.property)
      (Set.mem_range_self base)⟩
  have inj : Function.Injective shift := by
    intro x y he
    have h : x.val - u base = y.val - u base := congrArg Subtype.val he
    apply Subtype.ext
    simpa only [sub_add_cancel] using congrArg (fun w : Word 4 => w + u base) h
  letI : Fintype ↥W := Fintype.ofFinite _
  have hi := Fintype.card_le_of_injective shift inj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K:=F)] at hi
  change (suppPts u).card ≤ 2 ^ affDim u at hi
  rcases (show affDim u = 0 ∨ affDim u = 1 by omega) with h | h <;>
    rw [h] at hi <;> norm_num at hi <;> omega

private theorem unique_index (pts : Fin 8 → Word 4) {i k : Fin 8}
    (hi : i ∈ isolated (affineEval pts)) (eq : pts k = pts i) : k = i := by
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
  have h : unitAt i k = unitAt i i := by
    rw [← ha]
    change a.1 + a.2 (pts k) = a.1 + a.2 (pts i)
    rw [eq]
  by_contra ne
  unfold unitAt at h
  rw [Pi.single_eq_of_ne ne, Pi.single_eq_same] at h
  exact zero_ne_one h

theorem isolated_once (pts : Fin 8 → Word 4) {i : Fin 8}
    (hi : i ∈ isolated (affineEval pts)) : freq pts (pts i) = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨unique_index pts hi, congrArg pts⟩

private theorem split_support (pts : Fin 8 → Word 4) :
    suppPts pts = restPts pts ∪ singlePts pts ∧ Disjoint (restPts pts) (singlePts pts) ∧
    (singlePts pts).card = (isolated (affineEval pts)).card := by
  refine ⟨?_, ?_, Finset.card_image_iff.mpr ?_⟩
  · ext x
    rw [mem_supp, Finset.mem_union]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i ∈ isolated (affineEval pts)
      · exact Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      · exact Or.inl ((mem_supp (keptPoints pts) _).mpr ⟨⟨i,hi⟩,rfl⟩)
    · rintro (hx | hx)
      · obtain ⟨i,h⟩ := (mem_supp (keptPoints pts) _).mp hx
        exact ⟨i.val,h⟩
      · obtain ⟨i,_,h⟩ := Finset.mem_image.mp hx
        exact ⟨i,h⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,h⟩ := (mem_supp (keptPoints pts) _).mp hx
    obtain ⟨k,hk,h'⟩ := Finset.mem_image.mp hy
    have eq : i.val = k := unique_index pts (k := i.val) hk (h.trans h'.symm)
    exact i.property (by rw [eq]; exact hk)
  · intro i _ k hk eq
    exact unique_index pts hk eq

/-- A discrepancy supported on isolated indices can be corrected in the
    original evaluation image, with no change on any retained occurrence. -/
private theorem correct_on_isolated (A : Domain →ₗ[F] Word 8) (d : Word 8)
    (off : ∀ t, t ∉ isolated A → d t = 0) : d ∈ A.range := by
  rw [← BinaryD26.word_eq_sum_single d]
  apply Submodule.sum_mem
  intro t _
  by_cases ht : t ∈ isolated A
  · have h : unitAt t ∈ A.range := (Finset.mem_filter.mp ht).2
    exact A.range.smul_mem (d t) h
  · rw [off t ht, zero_smul]
    exact A.range.zero_mem

private theorem separator (s : Finset (Word 4)) (small : s.card ≤ 2)
    (x : Word 4) (hx : x ∈ s) :
    ∃ a : Domain, ∀ y ∈ s, a.1 + a.2 y = if y = x then 1 else 0 := by
  by_cases other : ∃ y ∈ s, y ≠ x
  · obtain ⟨y,hy,hyx⟩ := other
    have xy := Ne.symm hyx
    have pair : ({x,y} : Finset (Word 4)) = s :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
        (by rw [Finset.card_pair_eq_two_iff.mpr xy]; exact small)
    obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := Function.ne_iff.mp xy
    let l : Module.Dual F (Word 4) := LinearMap.proj k
    refine ⟨(-y k,l), ?_⟩
    intro z hz
    rw [← pair, Finset.mem_insert, Finset.mem_singleton] at hz
    change -y k + z k = if z = x then 1 else 0
    rcases hz with rfl | rfl
    · rw [if_pos rfl]
      exact (by decide : ∀ a b : F, a ≠ b → -b + a = 1) _ _ hk
    · rw [if_neg hyx, neg_add_cancel]
  · refine ⟨(1,0), ?_⟩
    intro z hz
    have eq : z = x := Classical.byContradiction fun ne => other ⟨z,hz,ne⟩
    simp [eq]

/-- A singleton on the remaining line would give another isolated index. -/
theorem remaining_twice (pts : Fin 8 → Word 4) (small : (restPts pts).card ≤ 2)
    (x : Word 4) (hx : x ∈ restPts pts) : 2 ≤ freq pts x := by
  obtain ⟨i,hi⟩ := (mem_supp (keptPoints pts) x).mp hx
  change pts i.val = x at hi
  by_contra lt
  have one : (Finset.univ.filter fun t => pts t = x).card ≤ 1 :=
    show freq pts x ≤ 1 by omega
  have soleIndex (t : Fin 8) (ht : pts t = x) : t = i.val :=
    Finset.card_le_one_iff.mp one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  obtain ⟨a,ha⟩ := separator (restPts pts) small x hx
  let A := affineEval pts
  have off (t : Fin 8) (ht : t ∉ isolated A) : (unitAt i.val - A a) t = 0 := by
    have hz := ha (pts t) ((mem_supp (keptPoints pts) _).mpr ⟨⟨t,ht⟩,rfl⟩)
    change unitAt i.val t - (a.1 + a.2 (pts t)) = 0
    rw [hz, sub_eq_zero]
    by_cases h : pts t = x
    · rw [if_pos h, soleIndex t h] <;> simp [unitAt]
    · have ne : t ≠ i.val := fun eq => h ((congrArg pts eq).trans hi)
      rw [if_neg h]
      exact Pi.single_eq_of_ne ne _
  have corr := correct_on_isolated A (unitAt i.val - A a) off
  have hu := A.range.add_mem corr (show A a ∈ A.range from ⟨a,rfl⟩)
  rw [sub_add_cancel] at hu
  exact i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)

private theorem split_counts (pts : Fin 8 → Word 4) :
    (∑ x ∈ restPts pts, freq pts x) + (isolated (affineEval pts)).card = 8 ∧
    supportProfile pts = (restPts pts).val.map (freq pts) +
      Multiset.replicate (isolated (affineEval pts)).card 1 := by
  obtain ⟨split,disj,card⟩ := split_support pts
  have once (x : Word 4) (hx : x ∈ singlePts pts) : freq pts x = 1 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact isolated_once pts hi
  constructor
  · have mass : 8 = ∑ x ∈ suppPts pts, freq pts x := by
      simpa only [Finset.card_univ, Fintype.card_fin, suppPts, freq] using
        Finset.card_eq_sum_card_image pts Finset.univ
    have ones : (∑ x ∈ singlePts pts, freq pts x) = (singlePts pts).card := by
      calc
        _ = ∑ _x ∈ singlePts pts, (1 : ℕ) := Finset.sum_congr rfl once
        _ = _ := by simp
    rw [split, Finset.sum_union disj, ones, card] at mass
    exact mass.symm
  · have map1 : (singlePts pts).val.map (freq pts) =
        (singlePts pts).val.map (fun _ => (1 : ℕ)) :=
      Multiset.map_congr rfl (fun x hx => once x hx)
    have vals : (suppPts pts).val = (restPts pts).val + (singlePts pts).val := by
      rw [split, ← Finset.disjUnion_eq_union _ _ disj] <;> rfl
    unfold supportProfile
    rw [vals, Multiset.map_add, map1, Multiset.map_const', Finset.card_val, card]

private theorem ordered_pair (s : Finset (Word 4)) (w : Word 4 → ℕ) (two : s.card = 2) :
    ∃ x y, x ≠ y ∧ s = {x,y} ∧ w y ≤ w x := by
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp two
  rcases le_total (w y) (w x) with le | le
  · exact ⟨x,y,ne,eq,le⟩
  · exact ⟨y,x,ne.symm,eq.trans (Finset.pair_comm x y),le⟩

private theorem classify_profile (pts : Fin 8 → Word 4)
    (sizes : ((isolated (affineEval pts)).card = 4 ∧ (restPts pts).card = 1) ∨
      (((isolated (affineEval pts)).card = 2 ∨ (isolated (affineEval pts)).card = 1) ∧
        (restPts pts).card = 2)) : FiveShapes pts := by
  obtain ⟨mass,prof⟩ := split_counts pts
  unfold FiveShapes
  rcases sizes with ⟨j,one⟩ | ⟨js,two⟩
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp one
    rw [hx, Finset.sum_singleton, j] at mass
    have four : freq pts x = 4 := by omega
    left
    rw [prof,hx,Finset.singleton_val,Multiset.map_singleton,four,j] <;> rfl
  · obtain ⟨x,y,ne,pair,order⟩ := ordered_pair (restPts pts) (freq pts) two
    have lower := remaining_twice pts two.le y (by rw [pair]; simp)
    have notin : x ∉ ({y} : Finset (Word 4)) := by simpa using ne
    rw [pair, Finset.sum_insert notin, Finset.sum_singleton] at mass
    rw [prof, pair, Finset.insert_val_of_notMem notin, Finset.singleton_val,
      Multiset.map_cons, Multiset.map_singleton]
    have parts :
        (freq pts x = 3 ∧ freq pts y = 3 ∧ (isolated (affineEval pts)).card = 2) ∨
        (freq pts x = 4 ∧ freq pts y = 2 ∧ (isolated (affineEval pts)).card = 2) ∨
        (freq pts x = 5 ∧ freq pts y = 2 ∧ (isolated (affineEval pts)).card = 1) ∨
        (freq pts x = 4 ∧ freq pts y = 3 ∧ (isolated (affineEval pts)).card = 1) := by omega
    right
    rcases parts with ⟨a,b,j⟩ | ⟨a,b,j⟩ | ⟨a,b,j⟩ | ⟨a,b,j⟩
    · left; rw [a,b,j] <;> rfl
    · right; left; rw [a,b,j] <;> rfl
    · right; right; left; rw [a,b,j] <;> rfl
    · right; right; right; rw [a,b,j] <;> rfl

/-- These statements refer to the original eight occurrences and their
    distinct values. In particular the profile counts the actual fibers. -/
structure SupportFacts (pts : Fin 8 → Word 4) : Prop where
  once : ∀ i ∈ isolated (affineEval pts), freq pts (pts i) = 1
  residual : (restPts pts).card = affDim (keptPoints pts) + 1
  twice : ∀ x ∈ restPts pts, 2 ≤ freq pts x
  independent : AffineIndependent F (fun x : ↥(suppPts pts) => x.val)
  shapes : FiveShapes pts

theorem support_of_rank (pts : Fin 8 → Word 4)
    (cases4 : FourCases (affDim pts) (isolated (affineEval pts)).card)
    (drop : affDim (keptPoints pts) + (isolated (affineEval pts)).card = affDim pts)
    (small : affDim (keptPoints pts) ≤ 1) : SupportFacts pts := by
  unfold FourCases at cases4
  obtain ⟨k,hk⟩ : ∃ k : Fin 8, k ∉ isolated (affineEval pts) := by
    by_contra! all
    have eight : (isolated (affineEval pts)).card = 8 := by
      rw [Finset.eq_univ_of_forall all]; decide
    omega
  have rest : (restPts pts).card = affDim (keptPoints pts) + 1 :=
    small_support (keptPoints pts) ⟨k,hk⟩ small
  have bound : (restPts pts).card ≤ 2 := by omega
  obtain ⟨split,disj,card⟩ := split_support pts
  have n : Fintype.card ↥(suppPts pts) = affDim pts + 1 := by
    rw [Fintype.card_coe, split, Finset.card_union_of_disjoint disj, card]
    omega
  refine ⟨fun _ hi => isolated_once pts hi, rest, remaining_twice pts bound, ?_, ?_⟩
  · apply (affineIndependent_iff_finrank_vectorSpan_eq F
      (fun x : ↥(suppPts pts) => x.val) n).mpr
    rw [range_supp pts] <;> rfl
  · exact classify_profile pts (by omega)

theorem support_of_hits (pts : Fin 8 → Word 4) (h4 : hits (affineEval pts) = 4) :
    SupportFacts pts := by
  obtain ⟨cases4,drop,small⟩ := hits_four_structure pts h4
  exact support_of_rank pts cases4 drop small

variable {C : BinaryCode 73} {U : Submodule F C}



theorem support_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        FourCases (affDim pts) (isolated (affineEval pts)).card ∧
        affDim (keptPoints pts) + (isolated (affineEval pts)).card = affDim pts ∧
        affDim (keptPoints pts) ≤ 1 ∧ SupportFacts pts := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,cases4,drop,small⟩ := hits_four_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,cases4,drop,small,
    support_of_rank pts cases4 drop small⟩

#check remaining_twice
#check support_of_hits
#check support_of_leaf
#print axioms isolated_once
#print axioms remaining_twice
#print axioms support_of_rank
#print axioms support_of_hits
#print axioms support_of_leaf

end
end Binary73.F4Support64

import Binary73.F3Rank93

namespace Binary73.F3Support93
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Rank62 F4Hits63 F3Rank93
open F4Support64 (suppPts freq singlePts restPts supportProfile isolated_once remaining_twice)
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/- Private finite-set lemmas, independent of the number of hits. -/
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

def Shape (pts : Fin 8 → Word 4) : Prop :=
  supportProfile pts = ↑([3,2,1,1,1] : List ℕ)

structure ThreeFacts (pts : Fin 8 → Word 4) : Prop where
  rank : affDim pts = 4
  singles : (isolated (affineEval pts)).card = 3
  line : affDim (keptPoints pts) = 1
  pair : (restPts pts).card = 2
  twice : ∀ x ∈ restPts pts, 2 ≤ freq pts x
  independent : AffineIndependent F (fun x : ↥(suppPts pts) => x.val)
  profile : Shape pts

theorem support_three (pts : Fin 8 → Word 4) (h3 : hits (affineEval pts) = 3) :
    ThreeFacts pts := by
  obtain ⟨_,rank,j,line⟩ := hits_three_structure pts h3
  obtain ⟨k,hk⟩ : ∃ k : Fin 8, k ∉ isolated (affineEval pts) := by
    by_contra! all
    have eight : (isolated (affineEval pts)).card = 8 := by
      rw [Finset.eq_univ_of_forall all]; decide
    omega
  have two : (restPts pts).card = 2 := by
    have h : (restPts pts).card = affDim (keptPoints pts) + 1 :=
      small_support (keptPoints pts) ⟨k,hk⟩ line.le
    omega
  obtain ⟨split,disj,card⟩ := split_support pts
  have n : Fintype.card ↥(suppPts pts) = affDim pts + 1 := by
    rw [Fintype.card_coe, split, Finset.card_union_of_disjoint disj, card]
    omega
  refine ⟨rank,j,line,two,remaining_twice pts two.le,?_,?_⟩
  · apply (affineIndependent_iff_finrank_vectorSpan_eq F
      (fun x : ↥(suppPts pts) => x.val) n).mpr
    rw [range_supp pts] <;> rfl
  · obtain ⟨mass,prof⟩ := split_counts pts
    obtain ⟨x,y,ne,pair,order⟩ := ordered_pair (restPts pts) (freq pts) two
    have lower := remaining_twice pts two.le y (by rw [pair]; simp)
    have notin : x ∉ ({y} : Finset (Word 4)) := by simpa using ne
    rw [pair, Finset.sum_insert notin, Finset.sum_singleton] at mass
    have hx : freq pts x = 3 := by omega
    have hy : freq pts y = 2 := by omega
    rw [Shape, prof, pair, Finset.insert_val_of_notMem notin, Finset.singleton_val,
      Multiset.map_cons, Multiset.map_singleton, hx, hy, j] <;> rfl

variable {C : BinaryCode 73} {U : Submodule F C}

theorem support_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 3 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 3 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 3 ∧
        ThreeFacts pts := by
  obtain ⟨ch,fam,three,ne,nt⟩ := leaf
  obtain ⟨pts,row,h3⟩ := physical_hits_three (cell_iff.mp cell).1 fam three
  exact ⟨ch,fam,three,ne,nt,pts,row,h3,support_three pts h3⟩

#check support_three
#check support_of_leaf
#print axioms support_three
#print axioms support_of_leaf

end
end Binary73.F3Support93

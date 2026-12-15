import Binary73.F4Sum66
import Binary73.Canonical51

namespace Binary73.F4Cover67
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65 F4Sum66
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false


def Five (v : Label) : Prop := v = 15 ∨ v = 7 ∨ v = 6 ∨ v = 2 ∨ v = 3

def directions (v : Label) : List Label :=
  (List.finRange 16).filter fun h => decide (h ≠ 0 ∧ h < (h ^^^ v))

def extendBy (xs : List Label) (q : Label) : List Label :=
  if q ∈ xs then xs else xs ++ xs.map (fun x => x ^^^ q)

def span16 (v h : Label) : List Label :=
  ([1,2,4,8] : List Label).foldl extendBy [0,v,h,v ^^^ h]

def origins (v h : Label) : List Label :=
  let xs := span16 v h
  ([0,4,8,12] : List ℕ).map fun i => (xs[i]?).getD 0

def lifted (v h o : Label) : List Label := (span16 v h).map fun x => x ^^^ o

def corners (v h o : Label) : List Label := [o, v ^^^ o, h ^^^ o, (v ^^^ h) ^^^ o]

def plane (v h o : Label) : Finset Label := (corners v h o).toFinset

/-- Keep the order of f_rows. Distinctness is tested on the unordered sets. -/
def planes (v : Label) : List (Finset Label) :=
  (directions v).flatMap fun h => (origins v h).map (plane v h)

/-- Each of the four points works as an origin, for either second generator. -/
def originOK (v h o : Label) : Bool :=
  decide ((plane v h o).card = 4 ∧ (lifted v h o).take 4 = corners v h o) &&
  (corners v h o).all fun b =>
    decide (plane v h b = plane v h o ∧ plane v (h ^^^ v) b = plane v h o)

abbrev DirectionFacts (v h : Label) : Prop :=
  (origins v h).length = 4 ∧ (origins v h).Nodup ∧
  (span16 v h).Perm (List.finRange 16) ∧
  (origins v h).flatMap (corners v h) = span16 v h ∧
  (origins v h).all (originOK v h) = true

/-- Only seven spans for each fixed sum. The four blocks concatenate to
    the original ordered span, not just to a permutation of it. -/
private theorem checked_directions (v : Label) (hv : Five v) :
    (directions v).all (fun h => decide (DirectionFacts v h)) = true := by
  unfold Five at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem direction_facts {v h : Label} (hv : Five v) (hh : h ∈ directions v) :
    DirectionFacts v h :=
  of_decide_eq_true (List.all_eq_true.mp (checked_directions v hv) h hh)

theorem count_planes (v : Label) (hv : Five v) :
    (directions v).length = 7 ∧ (directions v).Nodup ∧
    (planes v).length = 28 ∧ (planes v).Nodup := by
  unfold Five at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem directions_cover (v : Label) (hv : Five v) :
    ∀ h₀ : Label, h₀ ≠ 0 → h₀ ≠ v →
      h₀ ∈ directions v ∨ (h₀ ^^^ v) ∈ directions v := by
  unfold Five at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem cancel_xor : ∀ x o : Label, (x ^^^ o) ^^^ o = x := by decide +kernel

theorem lifted_perm {v h : Label} (hv : Five v) (hh : h ∈ directions v) (o : Label) :
    (lifted v h o).Perm (List.finRange 16) := by
  let shift : Equiv.Perm Label :=
    ⟨fun x => x ^^^ o, fun x => x ^^^ o, fun x => cancel_xor x o, fun x => cancel_xor x o⟩
  exact (((direction_facts hv hh).2.2.1).map shift).trans shift.map_finRange_perm

/-- No restriction on the translation b. The selected list starts with
    exactly the given four-point set, in the order of the selected chart. -/
theorem label_cover {v : Label} (hv : Five v) (h₀ b : Label) (hn : h₀ ≠ 0) (hd : h₀ ≠ v) :
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ (plane v h o).card = 4 ∧
      (lifted v h o).take 4 = corners v h o ∧ (lifted v h o).Perm (List.finRange 16) := by
  have sel : ∃ h ∈ directions v, h₀ = h ∨ h₀ = (h ^^^ v) := by
    rcases directions_cover v hv h₀ hn hd with left | right
    · exact ⟨h₀, left, Or.inl rfl⟩
    · exact ⟨h₀ ^^^ v, right, Or.inr (cancel_xor h₀ v).symm⟩
  obtain ⟨h,hh,gen⟩ := sel
  obtain ⟨_,_,perm,blocks,allOK⟩ := direction_facts hv hh
  have inside : b ∈ (origins v h).flatMap (corners v h) := by
    rw [blocks]
    exact perm.mem_iff.mpr (List.mem_finRange _)
  obtain ⟨o,ho,hb⟩ := List.mem_flatMap.mp inside
  have ok := List.all_eq_true.mp allOK o ho
  unfold originOK at ok
  obtain ⟨headOK,centres⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨card4,first⟩ := of_decide_eq_true headOK
  obtain ⟨same,other⟩ := of_decide_eq_true (List.all_eq_true.mp centres b hb)
  refine ⟨h,hh,o,ho,?_,card4,first,lifted_perm hv hh o⟩
  rcases gen with eq | eq
  · rw [eq]; exact same
  · rw [eq]; exact other

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {pts : Fin 8 → Word 4}

/-- K is selected by membership in the actual radical of U. -/
def chartK (ch : Chart C U) : Finset Label :=
  Finset.univ.filter fun i => (param ch.a i).val ∈ Intrinsic.radical U

def placedK (ch : Chart C U) (P : Placement pts) : Finset (Word 4) :=
  (chartK ch).image fun i => place P.L P.b (smallWord i)

theorem chartK_eq (p : Parent C U) (ch : Chart C U) :
    chartK ch = {0,1,2,3} := by
  ext i
  simp only [chartK, Finset.mem_filter, Finset.mem_univ, true_and, chart_radical p ch]
  exact (by decide : ∀ x : Label, x.val < 4 ↔ x ∈ ({0,1,2,3} : Finset Label)) i

theorem placedK_eq (p : Parent C U) (ch : Chart C U) (P : Placement pts) :
    placedK ch P =
      {P.b, P.L (smallWord 1) + P.b, P.L (smallWord 2) + P.b,
       (P.L (smallWord 1) + P.L (smallWord 2)) + P.b} := by
  simp only [placedK, chartK_eq p ch, Finset.image_insert, Finset.image_singleton,
    place_apply, show smallWord 0 = 0 by decide,
    show smallWord 3 = smallWord 1 + smallWord 2 by decide, map_zero, zero_add, map_add]

private theorem word_xor : ∀ i j : Label, smallWord (i ^^^ j) = smallWord i + smallWord j :=
  by decide +kernel

private theorem plane_image (v h b : Label) :
    (plane v h b).image smallWord =
      {smallWord b, smallWord v + smallWord b, smallWord h + smallWord b,
       (smallWord v + smallWord h) + smallWord b} := by
  simp only [plane, corners, List.toFinset_cons, List.toFinset_nil,
    LawfulSingleton.insert_empty_eq, Finset.image_insert, Finset.image_singleton, word_xor]

private theorem five_of_labels {l : List ℕ} {v : Label} (s : SumLabels l (smallWord v)) :
    Five v := by
  have inj : Function.Injective smallWord := Example50.enumSmall.injective
  unfold SumLabels at s
  unfold Five
  rcases s with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
  · exact Or.inl (inj h)
  · exact Or.inr (Or.inl (inj h))
  · exact Or.inr (Or.inr (Or.inl (inj h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (inj h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (inj h))))

/-- The old generator and translation are retained alongside their selected
    representatives. Only the four-point set, not its internal order, is fixed. -/
def Covered (ch : Chart C U) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16)

theorem cover_at_placement (p : Parent C U) (ch : Chart C U)
    (P : Placement pts) (sums : EightSums ch pts P) : Covered ch P := by
  obtain ⟨v,hv⟩ := Example50.enumSmall.surjective (P.L (smallWord 1))
  obtain ⟨h₀,hh⟩ := Example50.enumSmall.surjective (P.L (smallWord 2))
  obtain ⟨b,hb⟩ := Example50.enumSmall.surjective P.b
  change smallWord v = P.L (smallWord 1) at hv
  change smallWord h₀ = P.L (smallWord 2) at hh
  change smallWord b = P.b at hb
  have labels := sums.labels
  rw [← hv] at labels
  have five := five_of_labels labels
  have hn : h₀ ≠ 0 := by
    intro eq
    apply (by decide : smallWord 2 ≠ (0 : Word 4))
    apply P.L.injective
    rw [map_zero, ← hh, eq] <;> decide
  have hd : h₀ ≠ v := by
    intro eq
    apply (by decide : smallWord 2 ≠ smallWord 1)
    apply P.L.injective
    exact hh.symm.trans ((congrArg smallWord eq).trans hv)
  have actual : placedK ch P = (plane v h₀ b).image smallWord := by
    rw [placedK_eq p ch P, plane_image, hv, hh, hb]
  obtain ⟨h,hdir,o,ho,same,_,head4,perm⟩ := label_cover five h₀ b hn hd
  refine ⟨v,h₀,b,five,hv,hh,hb,hn,hd,actual,h,hdir,o,ho,same,?_,?_,perm⟩
  · unfold planes
    exact List.mem_flatMap.mpr ⟨h,hdir,List.mem_map.mpr ⟨o,ho,rfl⟩⟩
  · rw [actual, same, head4] <;> rfl

theorem cover_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ Covered ch P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums⟩ :=
    sums_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    cover_at_placement (cell_iff.mp cell).1 ch P sums⟩

#check direction_facts
#check count_planes
#check lifted_perm
#check label_cover
#check chartK_eq
#check placedK_eq
#check cover_at_placement
#check cover_of_leaf
#print axioms direction_facts
#print axioms count_planes
#print axioms lifted_perm
#print axioms label_cover
#print axioms chartK_eq
#print axioms placedK_eq
#print axioms cover_at_placement
#print axioms cover_of_leaf

end
end Binary73.F4Cover67

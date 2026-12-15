import Binary73.F4Cover67

namespace Binary73.F4Bridge68
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65 F4Sum66 F4Cover67
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false


def entry (v h i : Label) : Label := ((span16 v h)[i.val]?).getD 0

abbrev SpanLaw (v h : Label) : Prop :=
  (List.finRange 16).map (entry v h) = span16 v h ∧
  entry v h 0 = 0 ∧ entry v h 1 = v ∧ entry v h 2 = h ∧
  ∀ i j : Label, entry v h (i ^^^ j) = (entry v h i ^^^ entry v h j)

/-- The only new finite test. No loop over translations or physical rows. -/
private theorem checked_spans (v : Label) (hv : Five v) :
    (directions v).all (fun h => decide (SpanLaw v h)) = true := by
  unfold Five at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

variable {v h : Label}

theorem span_law (hv : Five v) (hh : h ∈ directions v) : SpanLaw v h :=
  of_decide_eq_true (List.all_eq_true.mp (checked_spans v hv) h hh)

theorem entry_bijective (hv : Five v) (hh : h ∈ directions v) :
    Function.Bijective (entry v h) := by
  apply Finite.surjective_iff_bijective.mp
  intro y
  have hy : y ∈ span16 v h :=
    (direction_facts hv hh).2.2.1.mem_iff.mpr (List.mem_finRange _)
  rw [← (span_law hv hh).1] at hy
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hy
  exact ⟨i,hi⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {pts : Fin 8 → Word 4} {pos : Position C U}

/-- Pull the chart XOR law back through this chart's linear equivalence. -/
private theorem word_add (ch : Chart C U) (i j : Label) :
    smallWord (i ^^^ j) = smallWord i + smallWord j := by
  apply ch.a.injective
  rw [map_add]
  exact chart_xor ch.a i j

/-- All sixteen values specify M, including both added basis directions. -/
theorem span_linear (ch : Chart C U) (hv : Five v) (hh : h ∈ directions v) :
    ∃ M : Word 4 ≃ₗ[F] Word 4,
      (∀ i : Label, M (smallWord i) = smallWord (entry v h i)) ∧
      M (smallWord 1) = smallWord v ∧ M (smallWord 2) = smallWord h := by
  obtain ⟨_,h0,h1,h2,hadd⟩ := span_law hv hh
  let f (x : Word 4) := smallWord (entry v h (Example50.enumSmall.symm x))
  have readF (i : Label) : f (smallWord i) = smallWord (entry v h i) := by
    change smallWord (entry v h (Example50.enumSmall.symm (Example50.enumSmall i))) = _
    rw [Equiv.symm_apply_apply]
  have addF (x y : Word 4) : f (x+y) = f x + f y := by
    obtain ⟨i,rfl⟩ := Example50.enumSmall.surjective x
    obtain ⟨j,rfl⟩ := Example50.enumSmall.surjective y
    change f (smallWord i + smallWord j) = f (smallWord i) + f (smallWord j)
    rw [← word_add ch i j, readF (i ^^^ j), readF i, readF j, hadd i j, word_add ch]
  have zeroF : f 0 = 0 := by
    have e := readF 0
    rw [h0, show smallWord 0 = 0 by decide] at e
    exact e
  let L : Word 4 →ₗ[F] Word 4 :=
    { toFun := f
      map_add' := addF
      map_smul' := by
        intro r x
        change f (r • x) = r • f x
        rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) r with rfl | rfl <;> simp [zeroF] }
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨j,rfl⟩ := Example50.enumSmall.surjective y
    obtain ⟨i,hi⟩ := (entry_bijective hv hh).2 j
    exact ⟨smallWord i, (readF i).trans (congrArg smallWord hi)⟩
  let M := LinearEquiv.ofBijective L (Finite.surjective_iff_bijective.mp sur)
  exact ⟨M,readF,(readF 1).trans (congrArg smallWord h1),
    (readF 2).trans (congrArg smallWord h2)⟩

/-- K in the old four-bit coordinates, defined using the actual radical. -/
def oldK (ch : Chart C U) : Finset (Word 4) := (chartK ch).image smallWord

def sigma (M : Word 4 ≃ₗ[F] Word 4) (o : Label) : Word 4 ≃ᵃ[F] Word 4 :=
  place M (smallWord o)

def back (P : Placement pts) (M : Word 4 ≃ₗ[F] Word 4) (o : Label) :
    Word 4 ≃ᵃ[F] Word 4 :=
  (sigma M o).trans (place P.L P.b).symm

theorem sigma_apply (M : Word 4 ≃ₗ[F] Word 4) (o : Label) (x : Word 4) :
    sigma M o x = M x + smallWord o := place_apply M (smallWord o) x

theorem sigma_list (ch : Chart C U) (hv : Five v) (hh : h ∈ directions v)
    (M : Word 4 ≃ₗ[F] Word 4) (hm : ∀ i : Label, M (smallWord i) = smallWord (entry v h i))
    (o : Label) :
    (List.finRange 16).map (fun i => sigma M o (smallWord i)) =
      (lifted v h o).map smallWord := by
  rw [lifted, ← (span_law hv hh).1, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i _
  change sigma M o (smallWord i) = smallWord (entry v h i ^^^ o)
  rw [sigma_apply, hm, word_add ch]

private theorem mapped_set (xs : List Label) (f : Label → Word 4) :
    (xs.map f).toFinset = xs.toFinset.image f := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

/-- The order is forgotten only after taking the first four values. -/
theorem sigma_K (p : Parent C U) (ch : Chart C U) (hv : Five v) (hh : h ∈ directions v)
    (M : Word 4 ≃ₗ[F] Word 4) (hm : ∀ i : Label, M (smallWord i) = smallWord (entry v h i))
    (o : Label) :
    (oldK ch).image (sigma M o) = ((lifted v h o).take 4).toFinset.image smallWord := by
  have head4 : ((List.finRange 16).take 4).map (fun i => sigma M o (smallWord i)) =
      ((lifted v h o).take 4).map smallWord := by
    rw [List.map_take, List.map_take, sigma_list ch hv hh M hm o]
  have labels : ((List.finRange 16).take 4).toFinset = chartK ch := by
    rw [chartK_eq p ch] <;> decide
  have sets := congrArg (fun xs : List (Word 4) => xs.toFinset) head4
  change (((List.finRange 16).take 4).map (fun i => sigma M o (smallWord i))).toFinset =
    (((lifted v h o).take 4).map smallWord).toFinset at sets
  rw [mapped_set, mapped_set, labels] at sets
  rw [oldK, Finset.image_image]
  exact sets

theorem back_K (p : Parent C U) (ch : Chart C U) (P : Placement pts)
    (hv : Five v) (hh : h ∈ directions v)
    (M : Word 4 ≃ₗ[F] Word 4) (hm : ∀ i : Label, M (smallWord i) = smallWord (entry v h i))
    (o : Label) (headK : placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord) :
    (oldK ch).image (back P M o) = oldK ch ∧ back P M o 0 ∈ oldK ch := by
  have fwd : (oldK ch).image (sigma M o) = (oldK ch).image (place P.L P.b) := by
    rw [sigma_K p ch hv hh M hm o, ← headK, oldK, Finset.image_image] <;> rfl
  have inv := congrArg (fun s : Finset (Word 4) => s.image (place P.L P.b).symm) fwd
  simp only [Finset.image_image, Function.comp_def, AffineEquiv.symm_apply_apply,
    Finset.image_id'] at inv
  have stable : (oldK ch).image (back P M o) = oldK ch := inv
  have zero : (0 : Word 4) ∈ oldK ch := by
    rw [oldK, chartK_eq p ch]
    exact Finset.mem_image.mpr ⟨0, by simp, by decide⟩
  have hz := Finset.mem_image_of_mem (back P M o) zero
  rw [stable] at hz
  exact ⟨stable,hz⟩

theorem back_v (P : Placement pts) (M : Word 4 ≃ₗ[F] Word 4) (o : Label)
    (hvL : smallWord v = P.L (smallWord 1)) (h1 : M (smallWord 1) = smallWord v) :
    (back P M o).linear (smallWord 1) = smallWord 1 := by
  change P.L.symm (M (smallWord 1)) = smallWord 1
  rw [h1, hvL, LinearEquiv.symm_apply_apply]

theorem row_count {ch : Chart C U} (row : PhysicalRow pos ch pts)
    (P : Placement pts) (M : Word 4 ≃ₗ[F] Word 4) (o : Label) (x : Word 4) :
    freq (place P.L P.b ∘ pts) (sigma M o x) =
      mult ch pos.f.val (Example50.enumSmall.symm (back P M o x)) :=
  original_count row P (sigma M o x)

/-- Indexed by the chosen labels and the same placement, with no new choice of origin. -/
structure Bridge (pos : Position C U) (ch : Chart C U) (P : Placement pts)
    (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4) : Prop where
  values : ∀ i : Label, M (smallWord i) = smallWord (entry v h i)
  firstDir : M (smallWord 1) = smallWord v
  secondDir : M (smallWord 2) = smallWord h
  ordered : (List.finRange 16).map (fun i => sigma M o (smallWord i)) =
    (lifted v h o).map smallWord
  stable : (oldK ch).image (back P M o) = oldK ch
  fixes : (back P M o).linear (smallWord 1) = smallWord 1
  origin : back P M o 0 ∈ oldK ch
  counts : ∀ x : Word 4, freq (place P.L P.b ∘ pts) (sigma M o x) =
    mult ch pos.f.val (Example50.enumSmall.symm (back P M o x))

theorem bridge_at {ch : Chart C U} (p : Parent C U) (row : PhysicalRow pos ch pts)
    (P : Placement pts) (hv : Five v) (hvL : smallWord v = P.L (smallWord 1))
    (hh : h ∈ directions v) (o : Label)
    (headK : placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord) :
    ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M := by
  obtain ⟨M,hm,h1,h2⟩ := span_linear ch hv hh
  obtain ⟨stable,hz⟩ := back_K p ch P hv hh M hm o headK
  exact ⟨M,hm,h1,h2,sigma_list ch hv hh M hm o,stable,
    back_v P M o hvL h1,hz,row_count row P M o⟩

/-- Strengthen the witnesses of Covered in place, retaining h₀ and b as well. -/
def Bridged (pos : Position C U) (ch : Chart C U) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M

theorem bridge_of_covered {ch : Chart C U} (p : Parent C U) (row : PhysicalRow pos ch pts)
    (P : Placement pts) (cover : Covered ch P) : Bridged pos ch P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm⟩ := cover
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,
    bridge_at p row P hv hvL hh o headK⟩

theorem bridge_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ Bridged pos ch P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,cover⟩ :=
    cover_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    bridge_of_covered (cell_iff.mp cell).1 row P cover⟩

#check span_law
#check entry_bijective
#check span_linear
#check sigma_list
#check sigma_K
#check back_K
#check back_v
#check row_count
#check bridge_at
#check bridge_of_covered
#check bridge_of_leaf
#print axioms span_law
#print axioms entry_bijective
#print axioms span_linear
#print axioms sigma_list
#print axioms sigma_K
#print axioms back_K
#print axioms back_v
#print axioms row_count
#print axioms bridge_at
#print axioms bridge_of_covered
#print axioms bridge_of_leaf

end
end Binary73.F4Bridge68

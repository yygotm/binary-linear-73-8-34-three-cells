import Binary73.F4EPairs76
import Mathlib.Data.Fintype.Fin

namespace Binary73.F4SharedCols77
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76
open Coincident52 (enum3 eval3 label7 labForm numOn count_score)
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {C : BinaryCode 73} {U Q : Submodule F C}

/-- Three basis evaluations of the very functional used in physicalCount.
    m is the OLD label, σ the common normalized linear shift. -/
def sitePoint (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4)
    (m : Label) (j : Fin 73) : Fin 8 :=
  enum3.symm (fun r => slotForm σ m j (b (Pi.single r 1)))

theorem sitePoint_eval (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4)
    (m : Label) (j : Fin 73) (u : Fin 8) :
    eval3 (sitePoint b σ m j) u = slotForm σ m j (b (bits u.val)) := by
  let d := (slotForm σ m j).comp b.toLinearMap
  have key : (bits (sitePoint b σ m j).val : Word 3) =
      fun r => d (Pi.single r 1) := enum3.apply_symm_apply _
  change dot (bits (sitePoint b σ m j).val : Word 3) (bits u.val) = d (bits u.val)
  conv_rhs => rw [← BinaryD26.word_eq_sum_single (bits u.val : Word 3), map_sum]
  simp only [dot, key, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)

/-- One ordering of the physical sites. Neither definition takes a direction u. -/
def orderedPoint (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4) (i : Fin 7)
    (ord : ↥(sitesOf ch G i) ≃ Fin (smallSize i)) (t : Fin (smallSize i)) : Fin 8 :=
  sitePoint b σ (oldLabel G (label7 i)) (ord.symm t).val

def pointList (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4) (i : Fin 7)
    (sz : (sitesOf ch G i).card = smallSize i) : List (Fin 8) :=
  List.ofFn (orderedPoint ch G b σ i ((sitesOf ch G i).equivFinOfCardEq sz))

theorem pointList_length (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4) (i : Fin 7)
    (sz : (sitesOf ch G i).card = smallSize i) :
    (pointList ch G b σ i sz).length = smallSize i := by
  rw [pointList, List.length_ofFn]

/-- Change the index of summation, retaining all repetitions in the list. -/
theorem ordered_score (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4) (i : Fin 7)
    (ord : ↥(sitesOf ch G i) ≃ Fin (smallSize i)) (u : Fin 8) :
    ((List.ofFn (orderedPoint ch G b σ i ord)).map fun q => sign (eval3 q u)).sum =
      ∑ j ∈ sitesOf ch G i, sign (slotForm σ (oldLabel G (label7 i)) j (b (bits u.val))) := by
  let f (j : Fin 73) := sign (slotForm σ (oldLabel G (label7 i)) j (b (bits u.val)))
  have pack :
      ((List.ofFn (orderedPoint ch G b σ i ord)).map fun q => sign (eval3 q u)).sum =
        ∑ t, sign (eval3 (orderedPoint ch G b σ i ord t) u) := by
    simp [List.map_ofFn, Function.comp_def, List.sum_ofFn]
  rw [pack]
  simp only [orderedPoint, sitePoint_eval]
  exact (ord.symm.sum_comp (fun j : sitesOf ch G i => f j.val)).trans
    (Finset.sum_coe_sort (sitesOf ch G i) f)

/-- A single list explains all directions, even zero. No projectivity here. -/
theorem pointList_reads (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4) (i : Fin 7)
    (sz : (sitesOf ch G i).card = smallSize i) (u : Fin 8) :
    numOn u (pointList ch G b σ i sz) = physicalCount ch G σ (b (bits u.val)) i := by
  have eq := count_score u (pointList ch G b σ i sz)
  have mapped : ((pointList ch G b σ i sz).map fun q => sign (eval3 q u)).sum =
      ∑ j ∈ sitesOf ch G i, sign (slotForm σ (oldLabel G (label7 i)) j (b (bits u.val))) :=
    ordered_score ch G b σ i ((sitesOf ch G i).equivFinOfCardEq sz) u
  rw [mapped, site_sum, sz, pointList_length] at eq
  omega

/-- A generator for a one-dimensional complement of D in Q. -/
theorem complement_direction (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ∃ y : pos.Q, ∀ z : pos.Q, ∃ d : D U pos.Q, ∃ t : F, z=d.val+t • y := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=F) (M:=C) pos.Q
  letI : AddCommGroup ↥(D U pos.Q) := Submodule.addCommGroup (R:=F) (M:=pos.Q) (D U pos.Q)
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl (D U pos.Q)
  letI : AddCommGroup ↥W := Submodule.addCommGroup (R:=F) (M:=pos.Q) W
  obtain ⟨dq,dd⟩ := dim_D (cell_iff.mp cell).1 pos.comp
  have so := cell.sOne
  have dims := Submodule.finrank_add_eq_of_isCompl hW
  have one : Module.finrank F W=1 := by omega
  obtain ⟨v,_,generates⟩ := finrank_eq_one_iff'.mp one
  refine ⟨v.val,?_⟩
  intro z
  have mem : z∈D U pos.Q ⊔ W := by rw [hW.sup_eq_top]; trivial
  obtain ⟨d,hd,w,hw,eq⟩ := Submodule.mem_sup.mp mem
  obtain ⟨t,ht⟩ := generates (⟨w,hw⟩ : W)
  refine ⟨⟨d,hd⟩,t,?_⟩
  exact eq.symm.trans (congrArg (fun u : pos.Q => d+u) (congrArg (fun x : W => x.val) ht).symm)

/-- This is the only use of the external Heavy71 input. -/
theorem column_injective (heavy : Heavy71) (p : Parent C U) (pos : Position C U) :
    Function.Injective (column C) := by
  intro j k eq
  by_contra ne
  exact no_repeated_nonzero heavy C p.rank8 p.even p.distance ne
    (full_parent p pos.e pos.eight j) eq

/-- The shift cancels because both slots use the same m and σ. -/
theorem same_on_D (b : Word 3 ≃ₗ[F] D U Q) (σ : D U Q →ₗ[F] Word 4)
    (m : Label) {j k : Fin 73} (same : sitePoint b σ m j = sitePoint b σ m k)
    (d : D U Q) : d.val.val.val j = d.val.val.val k := by
  let u := enum3.symm (b.symm d)
  have eu : b (bits u.val) = d := by
    change b (enum3 (enum3.symm (b.symm d))) = d
    rw [enum3.apply_symm_apply, b.apply_symm_apply]
  have eq := (sitePoint_eval b σ m j u).symm.trans
    ((congrArg (fun q => eval3 q u) same).trans (sitePoint_eval b σ m k u))
  rw [eu, slot_apply, slot_apply] at eq
  exact add_right_cancel eq

/-- Within one actual block, the three-bit point together with one bit at y
    separates the sites. The choice of y does not depend on the block. -/
theorem separate_sites (inj : Function.Injective (column C)) (pos : Position C U)
    (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U pos.Q) (σ : D U pos.Q →ₗ[F] Word 4) (i : Fin 7)
    (y : pos.Q) (spans : ∀ z : pos.Q, ∃ d : D U pos.Q, ∃ t : F, z = d.val + t • y)
    (j k : sitesOf ch G i)
    (same : sitePoint b σ (oldLabel G (label7 i)) j.val =
      sitePoint b σ (oldLabel G (label7 i)) k.val)
    (lastBit : y.val.val j.val = y.val.val k.val) : j = k := by
  have qeq (z : pos.Q) : z.val.val j.val = z.val.val k.val := by
    obtain ⟨d,t,eq⟩ := spans z
    rw [eq]
    change d.val.val.val j.val + t * y.val.val j.val =
      d.val.val.val k.val + t * y.val.val k.val
    rw [same_on_D b σ (oldLabel G (label7 i)) same d, lastBit]
  have lab (v : sitesOf ch G i) :
      atU (U:=U) v.val = labForm ch (oldLabel G (label7 i)) :=
    (Finset.mem_filter.mp (show v.val ∈ block (labForm ch (oldLabel G (label7 i)))
      from v.property)).2
  have cols : column C j.val = column C k.val := by
    ext x
    have mem : x ∈ U ⊔ pos.Q := by rw [pos.comp.sup_eq_top]; trivial
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp mem
    have a := DFunLike.congr_fun ((lab j).trans (lab k).symm) (⟨u,hu⟩ : U)
    change u.val j.val + z.val j.val = u.val k.val + z.val k.val
    exact congrArg₂ (·+·) a (qeq ⟨z,hz⟩)
  exact Subtype.ext (inj cols)

/-- Count the actual slots in a fiber, in any fixed enumeration of this block.
    Positions are counted with repetitions, not via the image of the point map. -/
theorem ordered_multiplicity (inj : Function.Injective (column C)) (pos : Position C U)
    (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (b : Word 3 ≃ₗ[F] D U pos.Q) (σ : D U pos.Q →ₗ[F] Word 4) (i : Fin 7)
    (ord : ↥(sitesOf ch G i) ≃ Fin (smallSize i))
    (y : pos.Q) (spans : ∀ z : pos.Q, ∃ d : D U pos.Q, ∃ t : F, z = d.val + t • y)
    (q : Fin 8) : (List.ofFn (orderedPoint ch G b σ i ord)).count q ≤ 2 := by
  let pts := orderedPoint ch G b σ i ord
  let slots := Finset.univ.filter (fun t => pts t = q)
  let extra (x : slots) : F := y.val.val (ord.symm x.val).val
  have injects : Function.Injective extra := by
    intro x w eq
    have atPoint (v : slots) : pts v.val = q := (Finset.mem_filter.mp v.property).2
    have sites := separate_sites inj pos ch G b σ i y spans (ord.symm x.val) (ord.symm w.val)
      ((atPoint x).trans (atPoint w).symm) eq
    exact Subtype.ext (ord.symm.injective sites)
  have le := Fintype.card_le_of_injective extra injects
  rw [Fintype.card_coe, show Fintype.card F = 2 by decide] at le
  have count : slots.card = (List.ofFn pts).count q := by
    simpa only [slots, List.Vector.get_ofFn, List.Vector.toList_ofFn] using
      (Fin.card_filter_univ_eq_vector_get_eq_count q (List.Vector.ofFn pts))
  exact count.symm.le.trans le

variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- The size proof, the basis bD and the shift σ all come from c.
    Each list is fixed before any direction is supplied. -/
def physicalLists (c : EPairRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) :
    List (Fin 8) :=
  pointList ch (back P M o) bD σ i (c.original.sizes i)

theorem shared_reads (c : EPairRows fam P v h o M idx bD ρ γ σ) (i : Fin 7) (u : Fin 8) :
    numOn u (physicalLists c i) = physicalCount ch (back P M o) σ (bD (bits u.val)) i :=
  pointList_reads ch (back P M o) bD σ i (c.original.sizes i) u

/-- All seven nonzero rows read the same family of seven physical lists.
    This equality uses no bound on the multiplicities. -/
theorem shared_counts (c : EPairRows fam P v h o M idx bD ρ γ σ)
    (u : Fin 8) (hu : u ≠ 0) :
    smallCountsList (List.ofFn (readNat ch (back P M o) σ (bD (bits u.val))))
        (if u = 1 then 1 else -1) =
      some (List.ofFn (fun i : Fin 7 => numOn u (physicalLists c i))) := by
  rw [c.original.indexed u hu]
  apply congrArg (fun ns : Fin 7 → ℕ => some (List.ofFn ns))
  funext i
  exact (shared_reads c i u).symm

/-- Choose y once, outside both quantifiers. -/
theorem shared_multiplicity (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (c : EPairRows fam P v h o M idx bD ρ γ σ) :
    ∀ i : Fin 7, ∀ q : Fin 8, (physicalLists c i).count q ≤ 2 := by
  have inj := column_injective heavy (cell_iff.mp cell).1 pos
  obtain ⟨y,spans⟩ := complement_direction cell pos
  intro i q
  exact ordered_multiplicity inj pos ch (back P M o) bD σ i
    ((sitesOf ch (back P M o) i).equivFinOfCardEq (c.original.sizes i)) y spans q

structure SharedRows (fam : Family pos ch) (P : Placement pts) (v h o : Label)
    (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (ρ γ σ : D U pos.Q →ₗ[F] Word 4) : Prop where
  original : EPairRows fam P v h o M idx bD ρ γ σ
  lengths : ∀ i, (physicalLists original i).length = smallSize i
  reads : ∀ i u, numOn u (physicalLists original i) =
    physicalCount ch (back P M o) σ (bD (bits u.val)) i
  multiplicity : ∀ i q, (physicalLists original i).count q ≤ 2
  indexed : ∀ u : Fin 8, u ≠ 0 →
    smallCountsList (List.ofFn (readNat ch (back P M o) σ (bD (bits u.val))))
        (if u = 1 then 1 else -1) =
      some (List.ofFn (fun i : Fin 7 => numOn u (physicalLists original i)))

theorem shared_at (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (c : EPairRows fam P v h o M idx bD ρ γ σ) :
    SharedRows fam P v h o M idx bD ρ γ σ :=
  ⟨c, fun i => pointList_length ch (back P M o) bD σ i (c.original.sizes i),
    shared_reads c, shared_multiplicity heavy cell c, shared_counts c⟩

def WithShared (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ (newToOld : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4), SharedRows fam P v h o M newToOld bD ρ γ σ

theorem shared_of_pairs (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (fam : Family pos ch)
    (P : Placement pts) (rows : WithEPairs fam P) : WithShared fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,d⟩ := rows
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,shared_at heavy cell d⟩

theorem shared_of_leaf (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithShared fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,rows⟩ :=
    pairs_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    shared_of_pairs heavy cell fam P rows⟩

#check sitePoint_eval
#check pointList_length
#check ordered_score
#check pointList_reads
#check complement_direction
#check column_injective
#check same_on_D
#check separate_sites
#check ordered_multiplicity
#check shared_reads
#check shared_counts
#check shared_multiplicity
#check shared_at
#check shared_of_pairs
#check shared_of_leaf
#print axioms sitePoint_eval
#print axioms pointList_length
#print axioms ordered_score
#print axioms pointList_reads
#print axioms complement_direction
#print axioms column_injective
#print axioms same_on_D
#print axioms separate_sites
#print axioms ordered_multiplicity
#print axioms shared_reads
#print axioms shared_counts
#print axioms shared_multiplicity
#print axioms shared_at
#print axioms shared_of_pairs
#print axioms shared_of_leaf

end
end Binary73.F4SharedCols77

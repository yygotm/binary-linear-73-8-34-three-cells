import Binary73.F6Moments55
import Binary73.Peak80054

namespace Binary73.F6
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open Leaf80054 (shifted onSites site_bits)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- Absolute value of the five-coordinate sign sum in the f direction. -/
def amplitude (t : Kind) : ℤ := if t = .F then 3 else 1

theorem f_scores {pos : Position C U} {ch : Chart C U} (p : Parent C U) (fam : Family pos ch)
    (i : Fin 8) : score (fam.sites i) pos.f = amplitude (fam.tag i) ∨
      score (fam.sites i) pos.f = -amplitude (fam.tag i) := by
  have facts := five_scores (values (fam.sites i) pos.f)
  have mt := minority_tag pos ch fam i
  by_cases strong : fam.tag i = .F
  · simpa only [amplitude,if_pos strong,score] using facts.2.2.mp (mt.mpr strong)
  · have bound := (physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)).normals pos.f
    have nn : ¬normal (fam.sites i) pos.f := fun n => (bound n).elim pos.fn (Ne.symm pos.ne)
    have no5 := facts.2.1.not.mp nn
    have no3 := facts.2.2.not.mp (mt.not.mpr strong)
    have all := facts.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at all
    simp only [amplitude,if_neg strong,score]
    omega

/-- In a weak direction the aligned coefficient is two. Therefore any point
    of multiplicity at least five has multiplicity exactly five. -/
private theorem align_peak (k : Label → Nat) (tag : Fin 8 → Kind) (S : Fin 8 → ℤ)
    (total : (∑ j,k j)=8) (six : tally tag .F=6)
    (fourier : ∀ i, hat (fun j => (k j:ℤ)) (oddLabel i) = -2*S i)
    (sizes : ∀ i, S i = amplitude (tag i) ∨ S i = -amplitude (tag i))
    (a : Label) (ha : 5 ≤ k a) :
    k a = 5 ∧ ∀ i, sign (bit (oddLabel i) a)*S i = -amplitude (tag i) := by
  have tot : (∑ j,(k j:ℤ))=8 := by exact_mod_cast total
  have bound (i : Fin 8) : 2*(k a:ℤ)-8 ≤ -2*(sign (bit (oddLabel i) a)*S i) := by
    have b := hat_peak (fun j => (k j:ℤ)) (fun j => Int.natCast_nonneg _) a (oddLabel i)
    rw [tot,fourier i] at b
    calc
      _ ≤ sign (bit (oddLabel i) a)*(-2*S i) := b
      _ = _ := by ring
  have peak (i : Fin 8) : sign (bit (oddLabel i) a)*S i = -amplitude (tag i) := by
    have b := bound i
    have hp : 0 < amplitude (tag i) := by unfold amplitude; split <;> decide
    have hs := (by decide : ∀ x : F, sign x=1 ∨ sign x= -1) (bit (oddLabel i) a)
    have opt : sign (bit (oddLabel i) a)*S i = amplitude (tag i) ∨
        sign (bit (oddLabel i) a)*S i = -amplitude (tag i) := by
      rcases hs with h|h <;> rcases sizes i with v|v <;> simp [h,v]
    rcases opt with h|h
    · rw [h] at b; omega
    · exact h
  have weak : ∃ i, tag i ≠ .F := by
    by_contra! allF
    have allEight : tally tag .F = 8 := by simp [tally,allF]
    omega
  obtain ⟨i,weak⟩ := weak
  have b := bound i
  rw [peak i,amplitude,if_neg weak] at b
  exact ⟨by omega,peak⟩

/-- The zero count is on the five distinct physical sites named by fam.
    This finite identity tests only one five-bit word, its common shift and tag. -/
private theorem count_shifted_zeros : ∀ (w : Word 5) (b : F) (t : Kind),
    sign b * (∑ j,sign (w j)) = -amplitude t →
    (Finset.univ.filter (fun j => w j+b=0)).card = (if t=.F then 1 else 2) := by
  decide +kernel

/-- All three conclusions refer to one point in the given real chart and family. -/
def Peak {pos : Position C U} {ch : Chart C U} (fam : Family pos ch) (a : Label) : Prop :=
  mult ch pos.f.val a = 5 ∧
  (wt (shifted pos ch a).val = 54 ∨ wt (shifted pos ch a).val = 56) ∧
  ∀ i : Fin 8, (Finset.univ.filter (fun j : Fin 5 =>
    onSites (shifted pos ch a) (fam.sites i) j = 0)).card =
      (if fam.tag i = .F then 1 else 2)


theorem peak_in_family {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (six : tally fam.tag .F=6) : ∃ a : Label, Peak fam a := by
  let k := mult ch pos.f.val
  let S (i : Fin 8) := score (fam.sites i) pos.f
  have out := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  have qf := (qzero p pos.f.val).mpr ((pos.zeroSet pos.f pos.fD).mpr (Or.inr rfl))
  obtain ⟨four,mass8,_,weight⟩ := ordinary_D_row p ch pos.comp pos.aligned pos.f pos.fn pos.fD
    out fam.sites fam.blocks
  have total : (∑ j,k j)=8 := mass8 qf
  have coeff (i : Fin 8) : hat (fun j => (k j:ℤ)) (oddLabel i) = -2*S i := four i
  have sizes (i : Fin 8) : S i = amplitude (fam.tag i) ∨ S i = -amplitude (fam.tag i) :=
    f_scores p fam i
  have power (i : Fin 8) : (transform (difference k) i)^2 =
      4+32*(if fam.tag i=.F then 1 else 0 : ℤ) := by
    rw [←odd_transform,coeff]
    rcases sizes i with h|h <;> rw [h] <;>
      by_cases tagF : fam.tag i=.F <;> norm_num [amplitude,tagF]
  obtain ⟨energy,budget⟩ := difference_moments k fam.tag total six power
  obtain ⟨a,ha⟩ := multiplicity_ge_five k energy budget
  obtain ⟨eq5,peak⟩ := align_peak k fam.tag S total six coeff sizes a ha
  refine ⟨a,eq5,?_,?_⟩
  · have w := weight a
    change (wt (shifted pos ch a).val:ℤ) =
      34+2*alpha (qbit pos.f.val.val) 0 a+4*(k a:ℤ) at w
    rw [qf,eq5] at w
    have bit01 : alpha 0 0 a=0 ∨ alpha 0 0 a=1 := by unfold alpha; split <;> simp
    rcases bit01 with h|h <;> rw [h] at w <;> omega
  · intro i
    rw [site_bits fam a i]
    exact count_shifted_zeros (values (fam.sites i) pos.f) (bit (oddLabel i) a) (fam.tag i) (peak i)

/-- Entry point in the trunk interface with Heavy71 as a hypothesis. Once a leaf
    supplies its physical Family, the common row lemma uses only Parent. -/
theorem peak_of_leaf (_heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) {nE nT : Nat} (leaf : AtLeaf pos 6 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F=6 ∧ tally fam.tag .E=nE ∧ tally fam.tag .T=nT ∧
      ∃ a : Label, Peak fam a := by
  obtain ⟨ch,fam,six,ne,nt⟩ := leaf
  exact ⟨ch,fam,six,ne,nt,peak_in_family (cell_iff.mp cell).1 fam six⟩

#check peak_of_leaf
#print axioms difference_moments
#print axioms multiplicity_ge_five
#print axioms peak_in_family
#print axioms peak_of_leaf

end
end Binary73.F6
import Binary73.Profile52
import Binary73.LocalPairs51

namespace Binary73.Leaf80054
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- The actual candidate word for a label in the chart of the leaf. -/
def shifted (pos : Position C U) (ch : Chart C U) (a : Label) : C :=
  pos.f.val + (param ch.a a).val

def oneZero (w : Word 5) : Prop := (Finset.univ.filter (fun j => w j = 0)).card = 1
def onSites (c : C) (s : Sites) : Word 5 := fun j => c.val (s j)

theorem all_F {pos : Position C U} {ch : Chart C U} (fam : Family pos ch)
    (eight : tally fam.tag .F = 8) (i : Fin 8) : fam.tag i = .F := by
  have all : Finset.univ.filter (fun i => fam.tag i = .F) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by change 8 ≤ tally fam.tag .F; omega)
  exact (Finset.mem_filter.mp (all.symm ▸ Finset.mem_univ i : i ∈ _)).2


theorem majority {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (eight : tally fam.tag .F = 8) :
    ∃ a : Label, 6 ≤ mult ch pos.f.val a ∧
      ∀ i, sign (bit (oddLabel i) a) * score (fam.sites i) pos.f = -3 := by
  have minor (i : Fin 8) : minority (fam.sites i) pos.f := by
    have hF : Fclass (fam.sites i) pos.f := (fam.exactClass i .F).mpr (all_F fam eight i)
    exact hF.2
  have qf := (qzero p pos.f.val).mpr ((pos.zeroSet pos.f pos.fD).mpr (Or.inr rfl))
  have out := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  obtain ⟨four,total,_,_⟩ := ordinary_D_row p ch pos.comp pos.aligned pos.f pos.fn pos.fD out
    fam.sites fam.blocks
  have scores (i : Fin 8) : score (fam.sites i) pos.f = 3 ∨ score (fam.sites i) pos.f = -3 :=
    (five_scores (values (fam.sites i) pos.f)).2.2.mp (minor i)
  have six (i : Fin 8) : isSix (hat (mass ch pos.f.val) (oddLabel i)) := by
    have h := scores i
    rw [four]; unfold isSix; omega
  obtain ⟨a,ha⟩ := all_minor_heavy (mult ch pos.f.val) (total qf) six
  refine ⟨a,ha,?_⟩
  intro i
  have lo := hat_peak (mass ch pos.f.val) (fun _ => Int.natCast_nonneg _) a (oddLabel i)
  have t : (∑ j,mass ch pos.f.val j)=8 := by
    change (∑ j,(mult ch pos.f.val j:ℤ))=8
    exact_mod_cast total qf
  have a6 : (6:ℤ) ≤ mass ch pos.f.val a := by
    change (6:ℤ) ≤ (mult ch pos.f.val a:ℤ); exact_mod_cast ha
  rw [four,t] at lo
  rcases scores i with h|h <;> rw [h] at lo ⊢ <;>
    rcases (by decide : ∀ t : F, sign t=1 ∨ sign t= -1) (bit (oddLabel i) a) with b|b <;>
      rw [b] at lo ⊢ <;> omega

theorem weight_exact {pos : Position C U} {ch : Chart C U} (heavy : Heavy71)
    (p : Parent C U) (a : Label) (ha : 6 ≤ mult ch pos.f.val a) :
    wt (shifted pos ch a).val = 58 := by
  have cap := Coincident52.weight_cap heavy p (full_parent p pos.e pos.eight) (shifted pos ch a)
  change 6 ≤ (wt (pos.f.val.val + (param ch.a a).val.val)-34)/4 at ha
  change wt (pos.f.val.val + (param ch.a a).val.val) ≤ 58 at cap
  change wt (pos.f.val.val + (param ch.a a).val.val) = 58
  omega

/-- Five actual coordinates, read in the order specified by the leaf. -/
theorem site_bits {pos : Position C U} {ch : Chart C U} (fam : Family pos ch)
    (a : Label) (i : Fin 8) :
    onSites (shifted pos ch a) (fam.sites i) =
      fun j => values (fam.sites i) pos.f j + bit (oddLabel i) a := by
  funext j
  have hj : fam.sites i j ∈ block (odd ch.a i) := by
    rw [←fam.blocks i]; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have atEq : atU (U:=U) (fam.sites i j) = odd ch.a i := (Finset.mem_filter.mp hj).2
  have u := (DFunLike.congr_fun atEq (param ch.a a)).trans (odd_reads_label ch i a)
  exact congrArg (fun t : F => values (fam.sites i) pos.f j + t) u

private theorem five_zero_iff : ∀ (w : Word 5) (b : F),
    (Finset.univ.filter (fun j => w j+b=0)).card=1 ↔
    sign b*(∑ j,sign (w j))= -3 := by decide +kernel

theorem one_zero_iff {pos : Position C U} {ch : Chart C U} (fam : Family pos ch)
    (a : Label) (i : Fin 8) :
    oneZero (onSites (shifted pos ch a) (fam.sites i)) ↔
    sign (bit (oddLabel i) a) * score (fam.sites i) pos.f = -3 := by
  rw [site_bits fam a i]
  exact five_zero_iff _ _

theorem heavy_and_zeros {pos : Position C U} {ch : Chart C U} (heavy : Heavy71)
    (p : Parent C U) (fam : Family pos ch) (eight : tally fam.tag .F = 8) :
    ∃ a : Label, 6 ≤ mult ch pos.f.val a ∧ wt (shifted pos ch a).val = 58 ∧
      ∀ i, oneZero (onSites (shifted pos ch a) (fam.sites i)) := by
  obtain ⟨a,ha,peak⟩ := majority p fam eight
  exact ⟨a,ha,weight_exact (pos:=pos) (ch:=ch) heavy p a ha,fun i => (one_zero_iff fam a i).mpr (peak i)⟩

end
end Binary73.Leaf80054
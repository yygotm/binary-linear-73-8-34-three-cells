import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import CodeArithmetic.Walsh
import Binary73.Chart50
import Binary73.Chart51
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Rows51
import Binary73.Cuts51
import Binary73.OutsideRow51
import Binary73.HeavyRow51
import Binary73.FZero49
import Binary73.F1Row106
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.E8Walsh121

namespace Binary73.E8T0
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

def eShift (pos : Binary73.Trunk51.Position C U) (ch : Binary73.Trunk51.Chart C U) (a : Binary73.Trunk51.Label) : C :=
  pos.e.val + (Binary73.Trunk51.param ch.a a).val

theorem all_E (fam : Binary73.Trunk51.Family pos ch) (eight : Binary73.Trunk51.tally fam.tag .E = 8) (i : Fin 8) :
    fam.tag i = .E := by
  classical
  have eq : Finset.univ.filter (fun i => fam.tag i = .E) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by change 8 ≤ Binary73.Trunk51.tally fam.tag .E; omega)
  have hit : i ∈ Finset.univ.filter (fun t => fam.tag t = .E) := by
    rw [eq] <;> exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hit).2

theorem signed_spectrum (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (eight : Binary73.Trunk51.tally fam.tag .E = 8) (i : Fin 8) :
    Binary73.FZero.transform (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) i = 6 * CodeArithmetic.sign (Binary73.F3Point93.pointD fam i (Binary73.F3Point93.eDir pos)) := by
  have h := (Binary73.F3Transport93.old_laws p fam (Binary73.F3Point93.eDir pos) (Binary73.F1T7.e_ne_zero pos) i).2
  rw [← Binary73.Trunk51.odd_transform]
  change Binary73.Trunk51.hat (Binary73.Trunk51.mass ch pos.e.val) (Binary73.Trunk51.oddLabel i) = _
  change Binary73.Trunk51.hat (Binary73.Trunk51.mass ch pos.e.val) (Binary73.Trunk51.oddLabel i) =
    -2 * Binary73.Trunk51.score (fam.sites i) pos.e at h
  rw [h,Binary73.F3Point93.e_score fam i,Binary73.E8T0.all_E fam eight i]
  simp only [Binary73.F3Point93.eFactor]
  ring

theorem e_spectrum (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch) (eight : Binary73.Trunk51.tally fam.tag .E = 8) :
    Binary73.E8T0.Spike (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) ∨ Binary73.E8T0.Four (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) := by
  apply Binary73.E8T0.spectrum_shape
  intro i
  rw [Binary73.E8T0.signed_spectrum p fam eight i]
  unfold CodeArithmetic.sign
  split <;> norm_num

theorem peak_shift (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch) (eight : Binary73.Trunk51.tally fam.tag .E = 8)
    (peak : Binary73.E8T0.Spike (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val))) :
    ∃ a : Binary73.Trunk51.Label, 6 ≤ Binary73.Trunk51.mult ch pos.e.val a ∧ ∀ i,
      CodeArithmetic.sign (Binary73.Trunk51.bit (Binary73.Trunk51.oddLabel i) a) = CodeArithmetic.sign (Binary73.F3Point93.pointD fam i (Binary73.F3Point93.eDir pos)) := by
  let d := Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)
  obtain ⟨x,six,rest⟩ := peak
  have dec (i : Fin 8) : Binary73.FZero.transform d i = Binary73.FZero.chi i x * d x := by
    unfold Binary73.FZero.transform
    apply Finset.sum_eq_single x
    · intro y _ ne
      change Binary73.FZero.chi i y * Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val) y = 0
      rw [rest y ne,mul_zero]
    · simp
  have signs : ∀ (i x : Fin 8),
      CodeArithmetic.sign (Binary73.Trunk51.bit (Binary73.Trunk51.oddLabel i) (Binary73.FZero.evenIndex x)) = Binary73.FZero.chi i x ∧
      CodeArithmetic.sign (Binary73.Trunk51.bit (Binary73.Trunk51.oddLabel i) (Binary73.FZero.oddIndex x)) = -Binary73.FZero.chi i x := by decide +kernel
  rcases six with h | h
  · refine ⟨Binary73.FZero.evenIndex x,?_,?_⟩
    · unfold Binary73.FZero.difference at h
      omega
    · intro i
      rw [(signs i x).1]
      have eq := (dec i).symm.trans (Binary73.E8T0.signed_spectrum p fam eight i)
      change Binary73.FZero.chi i x * Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val) x = _ at eq
      rw [h] at eq
      omega
  · refine ⟨Binary73.FZero.oddIndex x,?_,?_⟩
    · unfold Binary73.FZero.difference at h
      omega
    · intro i
      rw [(signs i x).2]
      have eq := (dec i).symm.trans (Binary73.E8T0.signed_spectrum p fam eight i)
      change Binary73.FZero.chi i x * Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val) x = _ at eq
      rw [h] at eq
      omega

theorem other_score (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch) (eight : Binary73.Trunk51.tally fam.tag .E = 8)
    (z : Binary73.Leaf50.D U pos.Q) (nz : z.val ≠ 0) (ne : z.val ≠ pos.e) (i : Fin 8) :
    Binary73.Trunk51.score (fam.sites i) z.val = CodeArithmetic.sign (Binary73.F3Point93.pointD fam i z) := by
  have h := Binary73.F3Transport93.score_factor (Binary73.F3Point93.sign_table p fam i) z nz
  rw [Binary73.E8T0.all_E fam eight i] at h
  by_cases hf : z.val = pos.f <;> simpa [Binary73.F3Transport93.factor,hf,ne,Binary73.F3Point93.fFactor] using h

end

#check Binary73.E8T0.eShift
#check Binary73.E8T0.all_E
#check Binary73.E8T0.signed_spectrum
#check Binary73.E8T0.e_spectrum
#check Binary73.E8T0.peak_shift
#check Binary73.E8T0.other_score

#print axioms Binary73.E8T0.eShift
#print axioms Binary73.E8T0.all_E
#print axioms Binary73.E8T0.signed_spectrum
#print axioms Binary73.E8T0.e_spectrum
#print axioms Binary73.E8T0.peak_shift
#print axioms Binary73.E8T0.other_score

end Binary73.E8T0

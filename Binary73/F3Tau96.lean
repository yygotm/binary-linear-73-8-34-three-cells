import Binary73.F3Signs96

namespace Binary73.F3T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Coincident52 (rad nZero rad_weight_sum pol gauss mixed twice_mixed)
open Leaf62056 (tau tauTerm)
open F4T1 (Ix plus low Frame weightAt Box Holds least least_le shape one_shape
  lowW lowW_le demand demand_le bonus)
open F4T2 (phase cut cut_out phase_zero pol_section highW)
open F3T3 (Exterior Silent innerSites silent_inside zero_character inner_moment flipIx)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- The f coset has bit 0 on J. For all other directions +1 is safe
    for each of these four coordinates (and attained on the e coset). -/
def fee (x : Ix) : ℤ := if x.1 = 1 then -32 else 32

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

theorem inside_of_fixed (W : Frame pos ch rs) {j : Fin 73}
    (hj : FixedSite W j) (notJ : j ∉ F6Upper57.J pos) :
    j ∈ Intrinsic.support U := by
  by_contra outside
  have out : j ∈ (Intrinsic.support U)ᶜ := Finset.mem_compl.mpr outside
  apply notJ
  refine Finset.mem_filter.mpr ⟨out,?_⟩
  obtain ⟨g,hg⟩ := W.fcoset
  have z := hj (1,0) (by decide)
  rw [hg,Leaf80054.shifted,Submodule.coe_add,Pi.add_apply,
    F6Upper57.outer_kills_U out,add_zero] at z
  exact z

/-- Scale by 16. A fixed positive sign loses two units precisely at
    bit one. On the 32-point annihilator the opposite rule holds. -/
theorem site_bound (p : Parent C U) (W : Frame pos ch rs) (ext : Exterior W)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (x : Ix) (j : Fin 73) :
    16 * tauTerm (W.word x) j ≤
      16 * (if Leaf62056.good C j then (1:ℤ) else 0) -
      2 * coeff W true j + 2 * (coeff W true j * sign ((W.word x).val j)) -
      coeff W false j * sign ((W.word x).val j) +
      fee x * (if j ∈ F6Upper57.J pos then 1 else 0) := by
  rw [small_coeff,wide_coeff]
  by_cases ho : j ∈ F6Upper57.J pos
  · have notS : ¬ Silent W j := fun h =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp ho).1) (silent_inside W ext h)
    have g := F6Upper57.good_on_J p ch pos ho
    have m := F6Upper57.mixed_on_J p ch pos ho
    by_cases hf : x.1 = 1
    · obtain ⟨v,hv⟩ := W.fcoset
      have zero : (W.word x).val j = 0 := by
        have eq : W.word x = Leaf80054.shifted pos ch (v x.2) :=
          (congrArg W.word (show x = (1,x.2) from Prod.ext hf rfl)).trans (hv x.2)
        rw [eq]
        exact F6Upper57.shifted_zero_on_J pos ch _ ho
      by_cases hfix : FixedSite W j <;>
        norm_num [tauTerm,g,Leaf62056.sigma,m,notS,ho,fee,hf,hfix,zero,sign]
    · by_cases hfix : FixedSite W j <;> by_cases z : (W.word x).val j = 0 <;>
        norm_num [tauTerm,g,Leaf62056.sigma,m,notS,ho,fee,hf,hfix,z,sign]
  rw [if_neg ho,mul_zero,add_zero]
  by_cases hj : FixedSite W j
  · obtain ⟨g,m⟩ := inner_sign p W s hs (inside_of_fixed W hj ho) hj
    by_cases hz : Silent W j <;> by_cases z : (W.word x).val j = 0 <;>
      norm_num [tauTerm,g,Leaf62056.sigma,m,hj,hz,z,sign]
  · have hn : ¬ Silent W j := fun h => hj (fun y hy => h y hy.1)
    rw [if_neg hj,if_neg hn]
    unfold tauTerm Leaf62056.sigma sign
    split_ifs <;> norm_num

def moment (W : Frame pos ch rs) (b : Bool) (x : Ix) : ℤ :=
  ∑ i : Ix, if band b i then 73 - 2 * (wt (W.word (plus i x)).val : ℤ) else 0

theorem moment_eq (W : Frame pos ch rs) (b : Bool) (x : Ix) :
    moment W b x = ∑ j : Fin 73, coeff W b j * sign ((W.word x).val j) := by
  have one (i : Ix) :
      (if band b i then 73 - 2 * (wt (W.word (plus i x)).val : ℤ) else 0) =
        ∑ j : Fin 73, (if band b i then sign ((W.word i).val j) else 0) *
          sign ((W.word x).val j) := by
    by_cases hi : band b i
    · have h : (∑ j, sign ((W.word (plus i x)).val j)) =
          73 - 2 * (wt (W.word (plus i x)).val : ℤ) := signed_univ _
      rw [if_pos hi,← h]
      simp only [W.add,Submodule.coe_add,Pi.add_apply,sign_add,if_pos hi]
    · simp [hi]
  unfold moment
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff,Finset.sum_mul]

theorem tau_bound (p : Parent C U) (W : Frame pos ch rs) (ext : Exterior W)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (x : Ix) :
    16 * tau (W.word x) ≤ 16 * (nZero C:ℤ) -
      2 * moment W true (0,0) + 2 * moment W true x - moment W false x + fee x * 4 := by
  have g : (∑ j : Fin 73,if Leaf62056.good C j then (1:ℤ) else 0)=(nZero C:ℤ) := by
    simp [Leaf62056.good,nZero,Finset.sum_boole]
  have n : (∑ j : Fin 73, if j ∈ F6Upper57.J pos then (1:ℤ) else 0)=4 := by
    rw [Finset.sum_ite_mem_eq (F6Upper57.J pos) (fun _ => (1:ℤ))]
    simp [F6Upper57.card_J p ch pos]
  have z : moment W true (0,0) = ∑ j : Fin 73, coeff W true j := by
    rw [moment_eq,W.zero]
    simp [sign]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => site_bound p W ext s hs x j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,g,n] at h
  rw [z,moment_eq W true x,moment_eq W false x]
  exact h

#check inside_of_fixed
#check site_bound
#check moment_eq
#check tau_bound
#print axioms inside_of_fixed
#print axioms site_bound
#print axioms moment_eq
#print axioms tau_bound

end
end Binary73.F3T2

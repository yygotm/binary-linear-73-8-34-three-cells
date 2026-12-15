import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import CodeArithmetic.Walsh
import Binary73.Types
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Gauss52
import Binary73.Exclusion52
import Binary73.Global62056
import Binary73.OuterJ57
import Binary73.OuterMixed57
import Binary73.F4Refine79
import Binary73.F4Frame89
import Binary73.F4Bounds89
import Binary73.F4Rad89
import Binary73.F3Inner95
import Binary73.F3Moments96
import Binary73.F3Signs96
import Binary73.F3Tau96
import Binary73.F3Cut96
import Binary73.F2Pair103

namespace Binary73.E8T0
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
  {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}
  {rs : Binary73.F4Refine79.Rows} {box : Binary73.F4T1.Box}

theorem site_ee (p : Binary73.Trunk51.Parent C U) (W : Binary73.F4T1.Frame pos ch rs) (ext : Binary73.F3T3.Exterior W)
    (s : Fin 7) (hs : (Binary73.F4T1.shape s).image W.word = Binary73.Coincident52.rad C) (a b : Binary73.Trunk51.Label) (j : Fin 73) :
    16 * (Binary73.Leaf62056.tauTerm (W.word (2,a)) j + Binary73.Leaf62056.tauTerm (W.word (2,b)) j) ≤
      16 * (if Binary73.Leaf62056.good C j then (1:ℤ) else 0) +
      16 * (if Binary73.Leaf62056.good C j then CodeArithmetic.sign ((W.word (Binary73.F4T1.plus (2,a) (2,b))).val j) else 0) -
      2 * Binary73.F3T2.coeff W true j -
      2 * (Binary73.F3T2.coeff W true j * CodeArithmetic.sign ((W.word (Binary73.F4T1.plus (2,a) (2,b))).val j)) +
      2 * (Binary73.F3T2.coeff W true j * CodeArithmetic.sign ((W.word (2,a)).val j)) +
      2 * (Binary73.F3T2.coeff W true j * CodeArithmetic.sign ((W.word (2,b)).val j)) -
      Binary73.F3T2.coeff W false j * CodeArithmetic.sign ((W.word (2,a)).val j) -
      Binary73.F3T2.coeff W false j * CodeArithmetic.sign ((W.word (2,b)).val j) +
      64 * (if j ∈ Binary73.F6Upper57.J pos then (1:ℤ) else 0) := by
  rw [W.add,Submodule.coe_add,Pi.add_apply,CodeArithmetic.sign_add,Binary73.F3T2.small_coeff,Binary73.F3T2.wide_coeff]
  by_cases ho : j ∈ Binary73.F6Upper57.J pos
  · have notS : ¬ Binary73.F3T3.Silent W j := fun h =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp ho).1) (Binary73.F3T3.silent_inside W ext h)
    have g := Binary73.F6Upper57.good_on_J p ch pos ho
    have m := Binary73.F6Upper57.mixed_on_J p ch pos ho
    obtain ⟨v,hv⟩ := W.fcoset
    have zero (t : Binary73.Trunk51.Label) : (W.word (1,t)).val j = 0 := by
      rw [hv t]
      exact Binary73.F6Upper57.shifted_zero_on_J pos ch (v t) ho
    have z (u : Binary73.Trunk51.Label) : (W.word (0,u)).val j = 0 := by
      have idu : Binary73.F4T1.plus (1,0) (1,u) = (0,u) :=
        (by decide : ∀ t : Binary73.Trunk51.Label, Binary73.F4T1.plus (1,0) (1,t) = (0,t)) u
      rw [← idu,W.add,Submodule.coe_add,Pi.add_apply,zero 0,zero u,add_zero]
    have one (b : Binary73.Trunk51.Label) : (W.word (2,b)).val j = 1 := by
      have idb : Binary73.F4T1.plus (2,0) (0,b) = (2,b) :=
        (by decide : ∀ t : Binary73.Trunk51.Label, Binary73.F4T1.plus (2,0) (0,t) = (2,t)) b
      have eb := ext j (Finset.mem_filter.mp ho).1
      rw [← idb,W.add,Submodule.coe_add,Pi.add_apply,eb,z b,add_zero]
    by_cases hfix : Binary73.F3T2.FixedSite W j <;>
      norm_num [Binary73.Leaf62056.tauTerm,g,Binary73.Leaf62056.sigma,m,notS,hfix,ho,one a,one b,CodeArithmetic.sign]
  rw [if_neg ho,mul_zero,add_zero]
  by_cases hj : Binary73.F3T2.FixedSite W j
  · obtain ⟨g,m⟩ := Binary73.F3T2.inner_sign p W s hs (Binary73.F3T2.inside_of_fixed W hj ho) hj
    by_cases hz : Binary73.F3T3.Silent W j <;> by_cases ha : (W.word (2,a)).val j = 0 <;>
      by_cases hb : (W.word (2,b)).val j = 0 <;>
      norm_num [Binary73.Leaf62056.tauTerm,g,Binary73.Leaf62056.sigma,m,hj,hz,ha,hb,CodeArithmetic.sign]
  · have hn : ¬ Binary73.F3T3.Silent W j := fun h => hj (fun y hy => h y hy.1)
    rw [if_neg hj,if_neg hn]
    unfold Binary73.Leaf62056.tauTerm Binary73.Leaf62056.sigma CodeArithmetic.sign
    split_ifs <;> norm_num


theorem tau_ee (p : Binary73.Trunk51.Parent C U) (W : Binary73.F4T1.Frame pos ch rs) (ext : Binary73.F3T3.Exterior W)
    (s : Fin 7) (hs : (Binary73.F4T1.shape s).image W.word = Binary73.Coincident52.rad C) (a b : Binary73.Trunk51.Label) :
    16 * (Binary73.Leaf62056.tau (W.word (2,a)) + Binary73.Leaf62056.tau (W.word (2,b))) ≤
      2592 - 8 * ((∑ r ∈ Binary73.Coincident52.rad C, (Binary58.wt r.val:ℤ)) +
        ∑ r ∈ Binary73.Coincident52.rad C, (Binary58.wt (W.word (Binary73.F4T1.plus (2,a) (2,b)) + r).val:ℤ)) -
      2 * Binary73.F3T2.moment W true (0,0) - 2 * Binary73.F3T2.moment W true (Binary73.F4T1.plus (2,a) (2,b)) +
      2 * Binary73.F3T2.moment W true (2,a) + 2 * Binary73.F3T2.moment W true (2,b) -
      Binary73.F3T2.moment W false (2,a) - Binary73.F3T2.moment W false (2,b) := by
  have g : (∑ j : Fin 73,if Binary73.Leaf62056.good C j then (1:ℤ) else 0)=(Binary73.Coincident52.nZero C:ℤ) := by
    simp [Binary73.Leaf62056.good,Binary73.Coincident52.nZero,Finset.sum_boole]
  have n : (∑ j : Fin 73, if j ∈ Binary73.F6Upper57.J pos then (1:ℤ) else 0) = 4 := by
    rw [Finset.sum_ite_mem_eq (Binary73.F6Upper57.J pos) (fun _ => (1:ℤ))]
    simp [Binary73.F6Upper57.card_J p ch pos]
  have z : Binary73.F3T2.moment W true (0,0) = ∑ j : Fin 73, Binary73.F3T2.coeff W true j := by
    rw [Binary73.F3T2.moment_eq,W.zero]
    simp [CodeArithmetic.sign]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => site_ee p W ext s hs a b j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,g,n] at h
  have tr := Binary73.F4T1.translate_sum p (W.word (Binary73.F4T1.plus (2,a) (2,b)))
  have rr := Binary73.Coincident52.rad_weight_sum p
  unfold Binary73.Leaf62056.tau
  rw [z,Binary73.F3T2.moment_eq W true (Binary73.F4T1.plus (2,a) (2,b)),Binary73.F3T2.moment_eq W true (2,a),
    Binary73.F3T2.moment_eq W true (2,b),Binary73.F3T2.moment_eq W false (2,a),Binary73.F3T2.moment_eq W false (2,b)]
  omega

end

#check Binary73.E8T0.site_ee
#check Binary73.E8T0.tau_ee

#print axioms Binary73.E8T0.site_ee
#print axioms Binary73.E8T0.tau_ee

end Binary73.E8T0

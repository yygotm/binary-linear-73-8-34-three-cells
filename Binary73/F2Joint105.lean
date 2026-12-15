import Binary73.F3Cut96

namespace Binary73.F2E4
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Coincident52 (rad nZero rad_weight_sum)
open Leaf62056 (tau tauTerm)
open F4T1 (Ix plus Frame Box Holds shape translate_sum demand demand_le bonus radCost cost_le)
open F3T3 (Exterior Silent silent_inside)
open F3T2 (FixedSite coeff small_coeff wide_coeff inside_of_fixed inner_sign
  moment moment_eq moment_bounds lower upper)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- true compares two e-coset words. false compares U and f+U. -/
def sideX (ee : Bool) (a : Label) : Ix := if ee then (2,a) else (0,a)
def sideY (ee : Bool) (b : Label) : Ix := if ee then (2,b) else (1,b)
def charge (ee : Bool) : ℤ := if ee then 64 else -64

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

/-- One common sign per coordinate for both shifts. In the unknown case
    the upper bound is 1 + t_z, since t_z = t_x * t_y. -/
theorem site_pair (p : Parent C U) (W : Frame pos ch rs) (ext : Exterior W)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (ee : Bool) (a b : Label) (j : Fin 73) :
    16 * (tauTerm (W.word (sideX ee a)) j + tauTerm (W.word (sideY ee b)) j) ≤
      16 * (if Leaf62056.good C j then (1:ℤ) else 0) +
      16 * (if Leaf62056.good C j then sign ((W.word (plus (sideX ee a) (sideY ee b))).val j) else 0) -
      2 * coeff W true j -
      2 * (coeff W true j * sign ((W.word (plus (sideX ee a) (sideY ee b))).val j)) +
      2 * (coeff W true j * sign ((W.word (sideX ee a)).val j)) +
      2 * (coeff W true j * sign ((W.word (sideY ee b)).val j)) -
      coeff W false j * sign ((W.word (sideX ee a)).val j) -
      coeff W false j * sign ((W.word (sideY ee b)).val j) +
      charge ee * (if j ∈ F6Upper57.J pos then (1:ℤ) else 0) := by
  rw [W.add,Submodule.coe_add,Pi.add_apply,sign_add,small_coeff,wide_coeff]
  by_cases ho : j ∈ F6Upper57.J pos
  · have notS : ¬ Silent W j := fun h =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp ho).1) (silent_inside W ext h)
    have g := F6Upper57.good_on_J p ch pos ho
    have m := F6Upper57.mixed_on_J p ch pos ho
    obtain ⟨v,hv⟩ := W.fcoset
    have zero (t : Label) : (W.word (1,t)).val j = 0 := by
      rw [hv t]
      exact F6Upper57.shifted_zero_on_J pos ch (v t) ho
    have z (u : Label) : (W.word (0,u)).val j = 0 := by
      have idu : plus (1,0) (1,u) = (0,u) :=
        (by decide : ∀ t : Label, plus (1,0) (1,t) = (0,t)) u
      rw [← idu,W.add,Submodule.coe_add,Pi.add_apply,zero 0,zero u,add_zero]
    have one (u : Label) : (W.word (2,u)).val j = 1 := by
      have idb : plus (2,0) (0,u) = (2,u) :=
        (by decide : ∀ t : Label, plus (2,0) (0,t) = (2,t)) u
      have eb := ext j (Finset.mem_filter.mp ho).1
      rw [← idb,W.add,Submodule.coe_add,Pi.add_apply,eb,z u,add_zero]
    cases ee <;> by_cases hfix : FixedSite W j <;>
      norm_num [sideX,sideY,charge,tauTerm,g,Leaf62056.sigma,m,notS,ho,hfix,z a,zero b,one a,one b,sign]
  rw [if_neg ho,mul_zero,add_zero]
  by_cases hj : FixedSite W j
  · obtain ⟨g,m⟩ := inner_sign p W s hs (inside_of_fixed W hj ho) hj
    by_cases hz : Silent W j <;> by_cases ha : (W.word (sideX ee a)).val j = 0 <;>
      by_cases hb : (W.word (sideY ee b)).val j = 0 <;>
      norm_num [tauTerm,g,Leaf62056.sigma,m,hj,hz,ha,hb,sign]
  · have hn : ¬ Silent W j := fun h => hj (fun y hy => h y hy.1)
    rw [if_neg hj,if_neg hn]
    unfold tauTerm Leaf62056.sigma sign
    split_ifs <;> norm_num

/-- The two radical sums use the same four words, including zero.
    Only J changes the constant, by four times the signed charge. -/
theorem pair_tau (p : Parent C U) (W : Frame pos ch rs) (ext : Exterior W)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (ee : Bool) (a b : Label) :
    16 * (tau (W.word (sideX ee a)) + tau (W.word (sideY ee b))) ≤
      2336 + charge ee * 4 - 8 * ((∑ r ∈ rad C, (wt r.val:ℤ)) +
        ∑ r ∈ rad C, (wt (W.word (plus (sideX ee a) (sideY ee b)) + r).val:ℤ)) -
      2 * moment W true (0,0) - 2 * moment W true (plus (sideX ee a) (sideY ee b)) +
      2 * moment W true (sideX ee a) + 2 * moment W true (sideY ee b) -
      moment W false (sideX ee a) - moment W false (sideY ee b) := by
  have g : (∑ j : Fin 73,if Leaf62056.good C j then (1:ℤ) else 0)=(nZero C:ℤ) := by
    simp [Leaf62056.good,nZero,Finset.sum_boole]
  have n : (∑ j : Fin 73, if j ∈ F6Upper57.J pos then (1:ℤ) else 0)=4 := by
    rw [Finset.sum_ite_mem_eq (F6Upper57.J pos) (fun _ => (1:ℤ))]
    simp [F6Upper57.card_J p ch pos]
  have z : moment W true (0,0) = ∑ j : Fin 73, coeff W true j := by
    rw [moment_eq,W.zero]
    simp [sign]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => site_pair p W ext s hs ee a b j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,g,n] at h
  have tr := translate_sum p (W.word (plus (sideX ee a) (sideY ee b)))
  have rr := rad_weight_sum p
  unfold tau
  rw [z,moment_eq W true (plus (sideX ee a) (sideY ee b)),moment_eq W true (sideX ee a),
    moment_eq W true (sideY ee b),moment_eq W false (sideX ee a),moment_eq W false (sideY ee b)]
  omega

#check site_pair
#check pair_tau
#print axioms site_pair
#print axioms pair_tau

end
end Binary73.F2E4

import Binary73.F4Trace89

namespace Binary73.F4T2
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81 F4ERefine82 F4Outer83
open Coincident52 (rad nZero qrad card_rad rad_weight_sum dir dir_inj dir_xor)
open Leaf62056 (k pairPi pairTerm tau tauTerm pi_identity)
open scoped BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F4Blocks84 F4Gate86 F4Scale86 F4Cache87 F4Reps87

open F4T1 (Ix plus low Frame weightAt Box Holds least least_le lowW lowW_le
  shape translate_sum joint_cut demand demand_le bonus radCost cost_le
  boxOK issue reject_issued narrowBox readPartner not_violates
  Trace trace_of_extracted makeFrame boxFor leader_values list_pick89 guarded_all_at)

open Coincident52 (indic pol cardC)

/-- q restricted to the actual seven-dimensional section. -/
def positiveQ (i : Ix) : Prop := (i.2.val < 4 ↔ i.1.val < 2)
instance (i : Ix) : Decidable (positiveQ i) := by unfold positiveQ; infer_instance
def phase (i : Ix) : ℤ := if positiveQ i then 1 else -1

/-- A specific low direction outside each of the seven possible radicals. -/
def cut (s : Fin 7) : Ix :=
  if s = 0 then (1,0) else if s.val ≤ 2 then (0,2) else (0,1)

theorem cut_out : ∀ s : Fin 7, cut s ∉ shape s ∧ positiveQ (cut s) := by
  decide +kernel

theorem cut_stable : ∀ (s : Fin 7) (u : Fin 8) (a : Label),
    positiveQ (plus (u,a) (cut s)) ↔ positiveQ (u,a) := by
  decide +kernel

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : Rows}

theorem phase_zero (p : Parent C U) (W : Frame pos ch rs) (x : Ix) :
    qbit (W.word x).val = 0 ↔ positiveQ x := by
  rcases x with ⟨u,a⟩
  rw [qzero p]
  have w := W.readW u a
  change wt (W.word (u,a)).val % 4 = 0 ↔ (a.val < 4 ↔ u.val < 2)
  by_cases h : u = 0
  · subst u
    have m : (wtLabel a : ℤ) % 4 = 0 ↔ a.val < 4 :=
      (by decide : ∀ i : Label, (wtLabel i : ℤ) % 4 = 0 ↔ i.val < 4) a
    simp only [weightAt,if_true] at w
    omega
  simp only [weightAt,if_neg h] at w
  split_ifs at w <;> omega

theorem pol_section (p : Parent C U) (W : Frame pos ch rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) :
    (Finset.univ.image W.word) =
      Finset.univ.filter (fun z : C => pol (W.word (cut s)) z = 0) := by
  let l := pol (W.word (cut s))
  have ne : l ≠ 0 := by
    intro e
    have mem : W.word (cut s) ∈ rad C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    rw [← hs] at mem
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp mem
    apply (cut_out s).1
    rw [← W.inj eq]
    exact hi
  have card : (Finset.univ.filter (fun z : C => l z = 0)).card = 128 := by
    have orth := char_sum l
    rw [if_neg ne] at orth
    have each (z : C) : sign (l z) = 2*(if l z = 0 then (1:ℤ) else 0)-1 := by
      unfold sign; split_ifs <;> norm_num
    simp only [each,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,
      Finset.sum_const,Finset.card_univ,cardC p,nsmul_eq_mul] at orth
    omega
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨⟨u,a⟩,_,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have flip := (phase_zero p W (plus (u,a) (cut s))).trans
      ((cut_stable s u a).trans (phase_zero p W (u,a)).symm)
    have q0 := (phase_zero p W (cut s)).mpr (cut_out s).2
    rw [W.add,Submodule.coe_add,qbit_add p,q0,add_zero] at flip
    exact (by decide : ∀ a b : F, (a+b=0 ↔ a=0) → b=0) _ _ flip
  · rw [Finset.card_image_of_injective _ W.inj,Finset.card_univ]
    exact card.le.trans (by decide : 128 ≤ Fintype.card Ix)

theorem total_surplus (p : Parent C U) (hf : full C) :
    (∑ z : C, surplus z) = 640 := by
  have vanish : (∑ z : C, ∑ j, sign (z.val j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have h := char_sum (column C j)
    rw [if_neg (hf j)] at h
    exact h
  have sc (z : C) : (∑ j,sign (z.val j)) = 5 - 2*surplus z := by
    have t : (∑ j,sign (z.val j)) = 73-2*(wt z.val:ℤ) := signed_univ _
    unfold surplus; omega
  simp only [sc,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,cardC p,nsmul_eq_mul] at vanish
  omega

/-- The two mixed sums have complementary indicators off the section.
    No lift of an exterior coordinate is chosen. -/
theorem mixed_pair (p : Parent C U) (W : Frame pos ch rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (x : Ix) :
    16*(tau (W.word x) + tau (W.word x + W.word (cut s))) =
      160 - 2*∑ i : Ix, phase (plus i x) * surplus (W.word i) := by
  let a := W.word x
  let v := W.word (cut s)
  let l := pol v
  have onH (i : Ix) : l (W.word i) = 0 := by
    have h := Finset.mem_image_of_mem W.word (Finset.mem_univ i)
    rw [pol_section p W s hs] at h
    exact (Finset.mem_filter.mp h).2
  have qv : qbit v.val = 0 := (phase_zero p W (cut s)).mpr (cut_out s).2
  let f (z : C) := sign (qbit (z+a).val) * surplus z
  have point (z : C) :
      surplus z * indic (z+a) + surplus z * indic (z+(a+v)) =
        surplus z + (if l z = 0 then f z else 0) := by
    have eq : qbit (z+(a+v)).val = qbit (z+a).val + l z := by
      rw [← add_assoc]
      change qbit ((z+a).val + v.val) = _
      rw [qbit_add p,qv,add_zero]
      have t : l (z+a) = l z := by rw [map_add,show l a=0 from onH x,add_zero]
      exact congrArg (qbit (z+a).val + ·) t
    unfold indic
    rw [eq]
    have vals : ∀ q b : F, ∀ n : ℤ,
        n*(if q=0 then 1 else 0) + n*(if q+b=0 then 1 else 0) =
        n + (if b=0 then sign q*n else 0) := by
      intro q b n
      have hb : b=0 ∨ b=1 := (by decide : ∀ t : F, t=0 ∨ t=1) b
      have hq : q=0 ∨ q=1 := (by decide : ∀ t : F, t=0 ∨ t=1) q
      have one : (1:F)+1=0 := by decide
      rcases hb with rfl | rfl <;> rcases hq with rfl | rfl <;> simp only [zero_add,add_zero,one] <;> norm_num [sign] <;> ring
    exact vals (qbit (z+a).val) (l z) (surplus z)
  have hf := full_parent p pos.e pos.eight
  have first := Leaf62056.mixed_identity p hf a
  have second := Leaf62056.mixed_identity p hf (a+v)
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => point z)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,total_surplus p hf,
    ← Finset.sum_filter] at h
  have sec : Finset.univ.filter (fun z => l z = 0) = Finset.univ.image W.word :=
    (pol_section p W s hs).symm
  rw [sec,Finset.sum_image W.inj.injOn] at h
  have read (i : Ix) : f (W.word i) = phase (plus i x)*surplus (W.word i) := by
    dsimp only [f,a]
    rw [← W.add,phase,sign,if_congr (phase_zero p W (plus i x)) rfl rfl]
  simp only [read] at h
  change 16*(tau a + tau (a+v)) = _
  omega

/-- The complementary difference uses just the weights of R and v+R. -/
theorem tau_difference (p : Parent C U) (a v : C) :
    2*(tau a - tau (a+v)) ≤
      (∑ r ∈ rad C, (wt (v+r).val:ℤ)) - ∑ r ∈ rad C, (wt r.val:ℤ) := by
  have each (j : Fin 73) : tauTerm a j - tauTerm (a+v) j ≤
      (if Leaf62056.good C j then (1:ℤ) else 0) -
      (if Leaf62056.good C j then sign (v.val j) else 0) := by
    unfold tauTerm Leaf62056.sigma
    rw [Submodule.coe_add,Pi.add_apply,sign_add]
    unfold sign
    split_ifs <;> norm_num
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at h
  have n : (∑ j : Fin 73, if Leaf62056.good C j then (1:ℤ) else 0) = (nZero C:ℤ) := by
    simp [Leaf62056.good,nZero,Finset.sum_boole]
  rw [n] at h
  have t := translate_sum p v
  have w := rad_weight_sum p
  unfold tau
  omega

#check cut_out
#check cut_stable
#check phase_zero
#check pol_section
#check total_surplus
#check mixed_pair
#check tau_difference
#print axioms cut_out
#print axioms cut_stable
#print axioms phase_zero
#print axioms pol_section
#print axioms total_surplus
#print axioms mixed_pair
#print axioms tau_difference

end
end Binary73.F4T2

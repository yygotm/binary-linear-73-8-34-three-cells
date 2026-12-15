import Binary73.F4Frame89

namespace Binary73.F4T1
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

-- Seven planes, including the harmless extra possibility K itself.
def shape (s : Fin 7) : Finset Ix :=
  let t : Fin 8 × Fin 8 × Fin 8 :=
    (![ (1,2,3), (1,4,5), (1,6,7), (2,4,6), (2,5,7), (3,4,7), (3,5,6) ] :
      Fin 7 → Fin 8 × Fin 8 × Fin 8) s
  {low 0,low t.1,low t.2.1,low t.2.2}

theorem shape_cover : ∀ i j : Fin 8, i ≠ 0 → j ≠ 0 → i ≠ j →
    ∃ s : Fin 7, shape s = {low 0,low i,low j,plus (low i) (low j)} := by
  decide +kernel

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : Rows}

theorem one_shape (p : Parent C U) (W : Frame pos ch rs) :
    ∃ s : Fin 7, (shape s).image W.word = rad C := by
  have hz : (0:C) ∈ rad C := by simp [rad]; ext; simp [Coincident52.pol,dot]
  have card : ((rad C).erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem hz,card_rad p]
  obtain ⟨x,y,z,xy,_,_,rep⟩ := Finset.card_eq_three.mp card
  have xm := Finset.mem_erase.mp (show x ∈ (rad C).erase 0 by rw [rep]; simp)
  have ym := Finset.mem_erase.mp (show y ∈ (rad C).erase 0 by rw [rep]; simp)
  have sum : x+y ∈ rad C := by
    have e (a : C) : a ∈ rad C ↔ a ∈ Coincident52.radSpace C := by
      simp [rad,Coincident52.radSpace]
    exact (e _).mpr ((Coincident52.radSpace C).add_mem ((e x).mp xm.2) ((e y).mp ym.2))
  obtain ⟨i,hi⟩ := W.roots x xm.2
  obtain ⟨j,hj⟩ := W.roots y ym.2
  have h0 : W.word (low 0) = 0 := W.zero
  have ip : i ≠ 0 := by intro e; subst i; exact xm.1 (hi.symm.trans h0)
  have jp : j ≠ 0 := by intro e; subst j; exact ym.1 (hj.symm.trans h0)
  have ij : i ≠ j := by intro e; subst j; exact xy (hi.symm.trans hj)
  obtain ⟨s,hs⟩ := shape_cover i j ip jp ij
  refine ⟨s, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · rw [hs]
    simp only [Finset.image_insert, Finset.image_singleton, W.add, h0,hi,hj]
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hz
    · exact xm.2
    · exact ym.2
    · exact sum
  · rw [card_rad p,Finset.card_image_of_injective _ W.inj]
    exact (by decide +kernel : ∀ s : Fin 7, 4 ≤ (shape s).card) s

/-- A sum of four weights reads the character on the SAME good columns,
    without choosing a sign for any of the unknowns. -/
theorem translate_sum (p : Parent C U) (z : C) :
    2 * (∑ j : Fin 73, if Leaf62056.good C j then sign (z.val j) else 0) =
      146 - ∑ r ∈ rad C, (wt (z+r).val : ℤ) := by
  let V := Coincident52.radSpace C
  have eq (r : C) : r ∈ rad C ↔ r ∈ V := by simp [rad,V,Coincident52.radSpace]
  have nc : Fintype.card V = 4 := (Fintype.card_ofFinset (rad C) eq).trans (card_rad p)
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup V := Submodule.addCommGroup (R:=F) (M:=C) V
  have col (j : Fin 73) : (∑ r : V, sign ((z+r.val).val j)) =
      4 * (if Leaf62056.good C j then sign (z.val j) else 0) := by
    let l : V →+ F := (column C j).comp V.subtype.toAddMonoidHom
    have iff : l=0 ↔ Leaf62056.good C j := by
      constructor
      · intro h r hr; exact DFunLike.congr_fun h (⟨r,(eq r).mp hr⟩ : V)
      · intro h; ext r; exact h r.val ((eq r.val).mpr r.property)
    have h := char_sum l
    rw [if_congr iff rfl rfl,nc] at h
    simp only [Submodule.coe_add,Pi.add_apply,sign_add,←Finset.mul_sum]
    change sign (z.val j) * (∑ r : V, sign (l r)) = _
    rw [h]
    split <;> ring
  have gram := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => col j)
  rw [Finset.sum_comm] at gram
  have w (r : V) : (∑ j,sign ((z+r.val).val j))=73-2*(wt (z+r.val).val:ℤ) :=
    signed_univ _
  simp only [w,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nc,
    nsmul_eq_mul] at gram
  rw [Finset.sum_subtype (rad C) eq (fun r : C => (wt (z+r).val:ℤ))]
  change 2 * _ = 146 - ∑ r : V, (wt (z+r.val).val:ℤ)
  omega

/-- The extra 16 applies only to two f shifts. For f,e no exterior sign
    is used. This also covers x=y and counts each copy of tau. -/
theorem joint_cut (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (x y : C) (both : Bool)
    (hf : both = true → ∃ i j, x = Leaf80054.shifted pos ch i ∧
      y = Leaf80054.shifted pos ch j) :
    tau x + tau y ≤ (nZero C:ℤ) +
      (∑ j : Fin 73, if Leaf62056.good C j then sign ((x+y).val j) else 0)
      - (if both then 16 else 0) := by
  have each (j : Fin 73) : tauTerm x j + tauTerm y j ≤
      (if Leaf62056.good C j then (1:ℤ) else 0) +
      (if Leaf62056.good C j then sign ((x+y).val j) else 0)
      - (if both then (4:ℤ) else 0) * (if j ∈ F6Upper57.J pos then 1 else 0) := by
    by_cases hj : both = true ∧ j ∈ F6Upper57.J pos
    · obtain ⟨a,b,rfl,rfl⟩ := hf hj.1
      have g := F6Upper57.good_on_J p ch pos hj.2
      have m := F6Upper57.mixed_on_J p ch pos hj.2
      have h1 := F6Upper57.shifted_zero_on_J pos ch a hj.2
      have h2 := F6Upper57.shifted_zero_on_J pos ch b hj.2
      rw [Submodule.coe_add,Pi.add_apply,h1,h2]
      norm_num [tauTerm,g,Leaf62056.sigma,m,h1,h2,hj.1,hj.2,sign]
    · have zero : (if both then (4:ℤ) else 0) *
          (if j ∈ F6Upper57.J pos then 1 else 0) = 0 := by
        by_cases h : both = true
        · rw [if_neg (fun h' => hj ⟨h,h'⟩),mul_zero]
        · rw [if_neg h,zero_mul]
      rw [zero,sub_zero,Submodule.coe_add,Pi.add_apply,sign_add]
      unfold tauTerm Leaf62056.sigma sign
      split_ifs <;> norm_num
  have g : (∑ j : Fin 73,if Leaf62056.good C j then (1:ℤ) else 0)=(nZero C:ℤ) := by
    simp [Leaf62056.good,nZero,Finset.sum_boole]
  have n : (∑ j : Fin 73, if j ∈ F6Upper57.J pos then (1:ℤ) else 0)=4 := by
    rw [Finset.sum_ite_mem_eq (F6Upper57.J pos) (fun _ => (1:ℤ))]
    simp [F6Upper57.card_J p ch pos]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,g,n] at h
  unfold tau
  cases both <;> norm_num at h ⊢ <;> omega

#check shape_cover
#check one_shape
#check translate_sum
#check joint_cut
#print axioms shape_cover
#print axioms one_shape
#print axioms translate_sum
#print axioms joint_cut

end
end Binary73.F4T1

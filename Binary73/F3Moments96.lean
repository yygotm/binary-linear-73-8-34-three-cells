import Binary73.F3Count95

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

/-- true selects the eight indices K + <f>, false the 32 indices K + D. -/
def band (b : Bool) (x : Ix) : Prop := x.2.val < 4 ∧ (b = false ∨ x.1.val < 2)
instance (b : Bool) (x : Ix) : Decidable (band b x) := by unfold band; infer_instance

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

def FixedSite (W : Frame pos ch rs) (j : Fin 73) : Prop :=
  ∀ x : Ix, band true x → (W.word x).val j = 0

def DZero (W : Frame pos ch rs) (j : Fin 73) : Prop :=
  ∀ u : Fin 8, (W.word (u,0)).val j = 0

def coeff (W : Frame pos ch rs) (b : Bool) (j : Fin 73) : ℤ :=
  ∑ x : Ix, if band b x then sign ((W.word x).val j) else 0

theorem wide_coeff (W : Frame pos ch rs) (j : Fin 73) :
    coeff W false j = if Silent W j then 32 else 0 := by
  have h := inner_moment W j
  by_cases hj : Silent W j <;> simpa [coeff,band,innerSites,hj] using h

theorem small_coeff (W : Frame pos ch rs) (j : Fin 73) :
    coeff W true j = if FixedSite W j then 8 else 0 := by
  unfold coeff
  by_cases hj : FixedSite W j
  · rw [if_pos hj]
    have n : (∑ x : Ix, if band true x then (1:ℤ) else 0) = 8 := by decide +kernel
    refine Eq.trans ?_ n
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : band true x
    · simp [hx,hj x hx,sign]
    · simp only [if_neg hx]
  rw [if_neg hj]
  have witness : ∃ w : Ix, band true w ∧ (W.word w).val j ≠ 0 := by
    by_contra none
    apply hj
    intro w hw
    by_contra nz
    exact none ⟨w,hw,nz⟩
  obtain ⟨w,hw,nz⟩ := witness
  let g (x : Ix) : ℤ := if band true x then sign ((W.word x).val j) else 0
  have pair (x : Ix) : g (plus x w) = -g x := by
    have lowEq : band true (plus x w) ↔ band true x := by
      have a := (by decide +kernel : ∀ a b : Label, b.val < 4 →
        ((a ^^^ b).val < 4 ↔ a.val < 4)) x.2 w.2 hw.1
      have u := (by decide +kernel : ∀ a b : Fin 8, b.val < 2 →
        ((a ^^^ b).val < 2 ↔ a.val < 2)) x.1 w.1 (hw.2.resolve_left (by decide))
      simp only [band,plus,a,u]
    have neg : sign ((W.word w).val j) = -1 := by simp [sign,nz]
    dsimp only [g]
    rw [W.add,Submodule.coe_add,Pi.add_apply,sign_add,neg,if_congr lowEq rfl rfl]
    split <;> ring
  have sum : (∑ x : Ix, g (plus x w)) = ∑ x : Ix, g x := Equiv.sum_comp (flipIx w) g
  simp only [pair,Finset.sum_neg_distrib] at sum
  change (∑ x : Ix, g x) = 0
  omega

theorem silent_iff (W : Frame pos ch rs) {j : Fin 73} (h : FixedSite W j) :
    Silent W j ↔ DZero W j := by
  constructor
  · exact fun hs u => hs (u,0) (show (0 : Label).val < 4 by decide)
  · intro dz x hx
    rcases x with ⟨u,a⟩
    have eq := W.add (u,0) (0,a)
    rw [(by decide +kernel : ∀ i : Fin 8, ∀ b : Label, plus (i,0) (0,b) = (i,b)) u a] at eq
    have ha : (W.word (0,a)).val j = 0 := h (0,a) ⟨hx,Or.inr (show (0 : Fin 8).val < 2 by decide)⟩
    rw [eq,Submodule.coe_add,Pi.add_apply,dz u,ha,zero_add]

/-- Translate by a low word outside the radical. The quadratic and
    column values of the translator are zero, so only its polar kernel remains. -/
theorem section_gauss_at (p : Parent C U) (W : Frame pos ch rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    {j : Fin 73} (hj : (W.word (cut s)).val j = 0) :
    gauss (column C j) = ∑ x : Ix, phase x * sign ((W.word x).val j) := by
  let v := W.word (cut s)
  let l := pol v
  let g (z : C) := sign (qbit z.val + z.val j)
  have qv : qbit v.val = 0 := (phase_zero p W (cut s)).mpr (cut_out s).2
  have vj : v.val j = 0 := hj
  have eq (z : C) : g z + g (z+v) = 2 * (if l z = 0 then g z else 0) := by
    have shift : g (z+v) = g z * sign (l z) := by
      dsimp only [g]
      rw [Submodule.coe_add,Pi.add_apply,qbit_add p,qv,vj,add_zero,add_zero,← sign_add]
      change sign (qbit z.val + l z + z.val j) = _
      rw [add_right_comm (qbit z.val) (l z) (z.val j)]
    rw [shift]
    by_cases hz : l z = 0 <;> simp [sign,hz] <;> ring
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => eq z)
  have perm : (∑ z : C, g (z+v)) = ∑ z : C, g z :=
    Equiv.sum_comp (Equiv.addRight v) g
  have sec : Finset.univ.filter (fun z => l z = 0) = Finset.univ.image W.word :=
    (pol_section p W s hs).symm
  rw [Finset.sum_add_distrib,perm,← Finset.mul_sum,← Finset.sum_filter,sec,
    Finset.sum_image W.inj.injOn] at h
  have read (i : Ix) : g (W.word i) = phase i * sign ((W.word i).val j) := by
    dsimp only [g]
    rw [sign_add,phase,sign,if_congr (phase_zero p W i) rfl rfl]
  simp only [read] at h
  change (∑ z : C, g z) = _
  omega


#check wide_coeff
#check small_coeff
#check silent_iff
#check section_gauss_at
#print axioms wide_coeff
#print axioms small_coeff
#print axioms silent_iff
#print axioms section_gauss_at

end
end Binary73.F3T2

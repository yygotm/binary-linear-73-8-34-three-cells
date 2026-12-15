import Binary73.F3Frame94

namespace Binary73.F3T3
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Coincident52 (rad nZero rad_weight_sum pol gauss mixed twice_mixed)
open Leaf62056 (tau tauTerm)
open F4T1 (Ix plus low Frame weightAt Box Holds least least_le shape one_shape
  translate_sum demand demand_le bonus radCost cost_le)
open F4T2 (phase cut cut_out phase_zero pol_section highW)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : F4Refine79.Rows} {box : Box}

/-- The physical e representative still reads as 1 at every exterior site. -/
def Exterior (W : Frame pos ch rs) : Prop :=
  ∀ j ∈ (Intrinsic.support U)ᶜ, (W.word (2,0)).val j = 1

/-- Vanishing on all 32 indices of D + K in the *same* coordinates. -/
def Silent (W : Frame pos ch rs) (j : Fin 73) : Prop :=
  ∀ x : Ix, x.2.val < 4 → (W.word x).val j = 0

def innerSites (W : Frame pos ch rs) : Finset (Fin 73) :=
  Finset.univ.filter (Silent W)

theorem silent_inside (W : Frame pos ch rs) (ext : Exterior W)
    {j : Fin 73} (hj : Silent W j) : j ∈ Intrinsic.support U := by
  by_contra out
  exact one_ne_zero ((ext j (Finset.mem_compl.mpr out)).symm.trans
    (hj (2,0) (by decide)))

/-- Translate by a low word outside the radical. The quadratic and
    column values of the translator are zero, so only its polar kernel remains. -/
theorem section_gauss (p : Parent C U) (W : Frame pos ch rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    {j : Fin 73} (hj : Silent W j) :
    gauss (column C j) = ∑ x : Ix, phase x * sign ((W.word x).val j) := by
  let v := W.word (cut s)
  let l := pol v
  let g (z : C) := sign (qbit z.val + z.val j)
  have qv : qbit v.val = 0 := (phase_zero p W (cut s)).mpr (cut_out s).2
  have vj : v.val j = 0 := hj (cut s) ((by decide : ∀ i : Fin 7, (cut i).2.val < 4) s)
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

theorem constant_on_D (W : Frame pos ch rs) {j : Fin 73} (hj : Silent W j)
    (u : Fin 8) (a : Label) : (W.word (u,a)).val j = (W.word (1,a)).val j := by
  have same (t : Fin 8) : (W.word (t,a)).val j = (W.word (0,a)).val j := by
    have eq := W.add (t,0) (0,a)
    rw [(by decide +kernel : ∀ i : Fin 8, ∀ b : Label, plus (i,0) (0,b) = (i,b)) t a] at eq
    rw [eq,Submodule.coe_add,Pi.add_apply,hj (t,0) (show (0 : Label).val < 4 by decide),zero_add]
  exact (same u).trans (same 1).symm

theorem zero_character (W : Frame pos ch rs) {j : Fin 73}
    (inside : j ∈ Intrinsic.support U) :
    (∑ a : Label, sign ((W.word (1,a)).val j)) = 0 := by
  obtain ⟨u,hu⟩ := (Finset.mem_filter.mp inside).2
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup U := Submodule.addCommGroup (R:=F) (M:=C) U
  let l : U →+ F := (column C j).comp U.subtype.toAddMonoidHom
  have ne : l ≠ 0 := fun h => hu (DFunLike.congr_fun h u)
  have orth := char_sum l
  rw [if_neg ne] at orth
  obtain ⟨g,hg⟩ := W.fcoset
  have total : (∑ a : Label, sign (l (param ch.a (g a)))) = 0 :=
    (Equiv.sum_comp (g.trans (param ch.a)) (fun t : U => sign (l t))).trans orth
  have term (a : Label) :
      sign ((W.word (1,a)).val j) = sign (pos.f.val.val j) * sign (l (param ch.a (g a))) := by
    rw [hg a,Leaf80054.shifted,Submodule.coe_add,Pi.add_apply,sign_add] <;> rfl
  simp_rw [term]
  rw [← Finset.mul_sum,total,mul_zero]

theorem negative_column (p : Parent C U) (W : Frame pos ch rs) (ext : Exterior W)
    (s : Fin 7) (hs : (shape s).image W.word = rad C)
    {j : Fin 73} (hj : Silent W j) :
    Leaf62056.good C j ∧ mixed (column C j) = -16 := by
  have inside := silent_inside W ext hj
  have one (a : Label) :
      (∑ u : Fin 8, phase (u,a) * sign ((W.word (u,a)).val j)) =
        4 * sign ((W.word (1,a)).val j) - (if a.val < 4 then 8 else 0) := by
    have ps : (∑ u : Fin 8, phase (u,a)) = if a.val < 4 then -4 else 4 :=
      (by decide +kernel : ∀ b : Label, (∑ u : Fin 8, phase (u,b)) =
        if b.val < 4 then -4 else 4) a
    have e (u : Fin 8) : phase (u,a) * sign ((W.word (u,a)).val j) =
        phase (u,a) * sign ((W.word (1,a)).val j) :=
      congrArg (fun z : F => phase (u,a) * sign z) (constant_on_D W hj u a)
    rw [Finset.sum_congr rfl (fun u _ => e u),← Finset.sum_mul,ps]
    by_cases ha : a.val < 4
    · norm_num [ha,hj (1,a) ha,sign]
    · simp only [if_neg ha,sub_zero]
  have result : gauss (column C j) = -32 := by
    rw [section_gauss p W s hs hj,Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [one]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,zero_character W inside,
      show (∑ a : Label, if a.val < 4 then (8:ℤ) else 0) = 32 by decide +kernel]
    norm_num
  constructor
  · intro r hr
    by_contra nz
    have bad := Coincident52.outside_vanish p (column C j) r hr nz
    rw [result] at bad
    omega
  · have eq := twice_mixed p (column C j) (full_parent p pos.e pos.eight j)
    rw [result] at eq
    omega

#check silent_inside
#check section_gauss
#check constant_on_D
#check zero_character
#check negative_column
#print axioms silent_inside
#print axioms section_gauss
#print axioms constant_on_D
#print axioms zero_character
#print axioms negative_column

end
end Binary73.F3T3

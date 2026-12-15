import Binary73.Spectrum51
import Binary73.CellControl50
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
variable {C : BinaryCode 73} {U : Submodule F C}

abbrev Label := Fin 16
def smallWord (i : Label) := (bits i.val : Word 4)
def bit (m i : Label) := dot (smallWord m) (smallWord i)
def param (a : Word 4 ≃ₗ[F] U) : Label ≃ U := Example50.enumSmall.trans a.toEquiv
theorem chart_xor (a : Word 4 ≃ₗ[F] U) (i j : Label) :
    param a (i ^^^ j) = param a i + param a j := by
  change a (smallWord _) = a (smallWord _) + a (smallWord _)
  rw [←map_add]
  exact congrArg a ((by decide +kernel : ∀ i j : Label, smallWord (i ^^^ j) = smallWord i + smallWord j) i j)

theorem chart_two (x : Spectrum C U) (p : Parent C U) :
    ∃ a : Word 4 ≃ₗ[F] U, param a 1 = x.v ∧ param a 2 = x.b := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup U := Submodule.addCommGroup (R:=F) (M:=C) U
  have vn : x.v ≠ 0 := by intro h; have w := x.wv; rw [h] at w; simp [wt] at w
  have bn : x.b ≠ 0 := by intro h; have w := x.wb; rw [h] at w; simp [wt] at w
  have bv : x.b ≠ x.v := by intro h; have w := x.wb; rw [h,x.wv] at w; contradiction
  have dim := dim_four p
  obtain ⟨b,li,hv,hb⟩ := threeChart x.v x.b vn bn bv (by omega)
  obtain ⟨g,gi,hg⟩ := grow li (by omega)
  have sur := (span_range_eq_top_iff_surjective_fintypeLinearCombination (R:=F) (v:=g)).mp
    (gi.span_eq_top_of_card_eq_finrank' (by simpa using dim.symm))
  let a := LinearEquiv.ofBijective (Fintype.linearCombination F g) ⟨gi.fintypeLinearCombination_injective,sur⟩
  refine ⟨a,?_,?_⟩
  · change (Fintype.linearCombination F g) (smallWord 1) = _
    rw [show smallWord 1 = Pi.single 0 1 by decide,Fintype.linearCombination_apply_single,one_smul]
    exact (hg 0).trans hv
  · change (Fintype.linearCombination F g) (smallWord 2) = _
    rw [show smallWord 2 = Pi.single 1 1 by decide,Fintype.linearCombination_apply_single,one_smul]
    exact (hg 1).trans hb

def wtLabel (i : Label) : Nat := if i=0 then 0 else if i=1 then 40 else if i=2 ∨ i=3 then 36 else 34

structure Chart (C : BinaryCode 73) (U : Submodule F C) where
  a : Word 4 ≃ₗ[F] U
  w : ∀ i, wt (param a i).val.val = wtLabel i

theorem chart_exists (p : Parent C U) : Nonempty (Chart C U) := by
  obtain ⟨x⟩ := spectrum_exists p
  obtain ⟨a,h1,h2⟩ := chart_two x p
  have h0 : param a 0 = 0 := by change a (smallWord 0)=0; rw [show smallWord 0=0 by decide,map_zero]
  have h3 : param a 3 = x.c := by
    exact (show param a 3 = param a 2 + x.v from (chart_xor a 2 1).trans (by rw [h1])).trans (by
      rw [←spectrum_plane p x, h2,←add_assoc]
      have bb : x.b+x.b=0 := by ext i; exact (by decide : ∀ t : F, t+t=0) _
      rw [bb,zero_add])
  refine ⟨⟨a,?_⟩⟩
  intro i
  have pr := x.profile (param a i)
  rw [←h0,←h1,←h2,←h3] at pr
  simp only [Equiv.apply_eq_iff_eq] at pr
  fin_cases i <;> norm_num [wtLabel, Fin.isValue] at pr ⊢ <;> omega

theorem form_label (a : Word 4 ≃ₗ[F] U) (l : Module.Dual F U) :
    ∃ m : Label, ∀ i, l (param a i) = bit m i := by
  let co : Word 4 := fun j => l (a (Pi.single j 1))
  obtain ⟨m,hm⟩ := Example50.enumSmall.surjective co
  change smallWord m = co at hm
  refine ⟨m,?_⟩
  intro i
  change l (a (smallWord i)) = dot _ _
  conv_lhs => rw [←BinaryD26.word_eq_sum_single (smallWord i),map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  rw [hm]
  exact mul_comm _ _

/-- Half-weight parity on an even word, valued in the binary field. -/
def qbit (w : Word 73) : F := ((wt w / 2 : Nat) : F)
theorem qbit_add (p : Parent C U) (x y : C) :
    qbit (x.val+y.val) = qbit x.val + qbit y.val + dot x.val y.val := by
  have hw := weight_add x.val y.val
  obtain ⟨i,hi⟩ := p.even x
  obtain ⟨j,hj⟩ := p.even y
  obtain ⟨k,hk⟩ := p.even (x+y)
  change wt (x.val+y.val) = 2*k at hk
  change wt (x.val+y.val) + 2*overlap x.val y.val = wt x.val+wt y.val at hw
  unfold qbit
  change _ = _ + _ + ∑ t, x.val t*y.val t
  rw [←overlap_mod,←Nat.cast_add,←Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  change _ % 2 = _ % 2
  omega

def qLabel (i : Label) : F := ((wtLabel i / 2 : Nat) : F)
theorem coset_form (p : Parent C U) (ch : Chart C U) (z : C) :
    ∃ m : Label, (∀ i, (Intrinsic.evalOn U z) (param ch.a i) = bit m i) ∧
      ∀ i, qbit (z.val+(param ch.a i).val.val) = qbit z.val + qLabel i + bit m i := by
  obtain ⟨m,hm⟩ := form_label ch.a (Intrinsic.evalOn U z)
  refine ⟨m,hm,?_⟩
  intro i
  rw [qbit_add p z (param ch.a i).val]
  change _ + qbit _ + (Intrinsic.evalOn U z) _ = _
  rw [hm]
  simp only [qbit,qLabel,ch.w]

end
end Binary73.Trunk51

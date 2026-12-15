import Binary73.Delta51
import Binary73.Frame51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

private def qC (z : C) := qbit z.val
private theorem derivative (p : Parent C U) (x y z : C) :
    qC (x+y+z)-qC (x+y)-qC (x+z)+qC x = dot y.val z.val := by
  have a (u v : C) : qC (u+v) = qC u + qC v + dot u.val v.val := qbit_add p u v
  rw [a (x+y) z,a x z,Submodule.coe_add,dot_add_left]; ring

private theorem cube_sum (p : Parent C U) (x y z w : C) :
    qC x + qC (x+y) + qC (x+z) + qC (x+y+z) +
    qC (x+w) + qC (x+w+y) + qC (x+w+z) + qC (x+w+y+z)=0 := by
  have a := derivative p x y z
  have b := derivative p (x+w) y z
  have neg (u : F) : -u=u := (by decide : ∀ t : F,-t=t) u
  simp only [sub_eq_add_neg,neg] at a b
  have ab := congrArg₂ (·+·) a b
  rw [(by decide : ∀ t : F, t+t=0) _] at ab
  convert ab using 1 <;> abel

/-- Sum of the zeros of the half-weight quadratic form on any physical four-space.
    Each coordinate half-space is an affine 3-cube, so the parity is zero. -/
theorem zero_vector_sum (p : Parent C U) (a : Word 4 ≃ₗ[F] Q) :
    (∑ z ∈ Finset.univ.filter (fun z : Q => qbit z.val.val=0),z)=0 := by
  let val (i : Label) := qC (param a i).val
  have eq8 (x y z w : Label) :
      val x + val (x^^^y) + val (x^^^z) + val ((x^^^y)^^^z) +
      val (x^^^w) + val ((x^^^w)^^^y) + val ((x^^^w)^^^z) + val (((x^^^w)^^^y)^^^z)=0 := by
    simpa only [val,chart_xor,Submodule.coe_add] using cube_sum p (param a x).val (param a y).val (param a z).val (param a w).val
  have valsum (k : Fin 4) :
      (∑ i : Label, (1-val i)*(smallWord i k))=0 := by
    have h0 := eq8 1 2 4 8
    have h1 := eq8 2 1 4 8
    have h2 := eq8 4 1 2 8
    have h3 := eq8 8 1 2 4
    have strip (x : F) : 1-x=1+x := (by decide : ∀ t : F, 1-t=1+t) x
    have eight : (8:F)=0 := by decide
    fin_cases k <;>
      norm_num [Fin.sum_univ_succ,smallWord,bits,strip,Fin.isValue] at h0 h1 h2 h3 ⊢
    all_goals try simp (config := {decide := true}) only [ite_true,ite_false,zero_add]
    all_goals first | linear_combination h0 + eight | linear_combination h1 + eight | linear_combination h2 + eight | linear_combination h3 + eight
  have eqv : (∑ i : Label, (1-val i) • smallWord i)=0 := by
    funext k; simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using valsum k
  have h := congrArg a eqv
  rw [map_sum,map_zero] at h
  simp only [map_smul] at h
  have point (i : Label) : (1-val i) • a (smallWord i) =
      if qbit (param a i).val.val=0 then param a i else 0 := by
    change (1-qbit (param a i).val.val) • param a i = _
    rcases (by decide : ∀ t : F,t=0 ∨ t=1) (qbit (param a i).val.val) with h|h <;> simp [h]
  simp_rw [point] at h
  rw [Finset.sum_filter]
  exact ((param a).sum_comp (fun z : Q => if qbit z.val.val=0 then z else 0)).symm.trans h

def zeroFrame (Q : Submodule F C) := (Finset.univ.filter (fun z : Q => qbit z.val.val=0)).erase 0

theorem zero_frame_facts (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (al : Aligned U Q)
    (s0 : Intrinsic.sIndex U=0) (a : Word 4 ≃ₗ[F] Q) :
    (∀ z : Q, z∈D U Q) ∧ (zeroFrame Q).card=5 ∧ (0:Q) ∉ zeroFrame Q ∧ (∑ z∈zeroFrame Q,z)=0 := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  have dr := (dim_D p hc).2
  have dQ := (dim_D p hc).1
  have topD : D U Q=⊤ := by
    by_contra ne
    have h := Submodule.finrank_lt_finrank_of_lt (show D U Q < ⊤ from lt_top_iff_ne_top.mpr ne)
    rw [finrank_top] at h; omega
  have all (z : Q) : z∈D U Q := topD.symm ▸ Submodule.mem_top
  have n : Fintype.card (D U Q)=16 := by
    letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
    letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
    letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F (D U Q)=4 by omega]; decide
  have count := delta_formula p ch hc al
  rw [p.delta144,n] at count
  have qZ : qZeros U Q = Finset.univ.filter (fun z : Q => qbit z.val.val=0) := by simp [qZeros,all]
  have six : (qZeros U Q).card=6 := by omega
  have origin := zero_in U Q
  rw [qZ] at six origin
  refine ⟨all,?_,Finset.notMem_erase _ _,?_⟩
  · unfold zeroFrame; rw [Finset.card_erase_of_mem origin,six]
  · have h := Finset.sum_erase_add (s:=Finset.univ.filter (fun z : Q => qbit z.val.val=0)) (f:=id) origin
    simpa [zeroFrame,zero_vector_sum p a] using h

end
end Binary73.Trunk51

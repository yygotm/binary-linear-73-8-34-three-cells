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
import Binary73.LocalPairs51
import Binary73.PairMoment51
import Binary73.Leaf80054
import Binary73.F3Transport93
import Binary73.F3Point93
import Binary73.E8Row121

namespace Binary73.E8T0
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem row_product (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch) (eight : Binary73.Trunk51.tally fam.tag .E = 8)
    (a : Binary73.Trunk51.Label) (aligned : ∀ i, CodeArithmetic.sign (Binary73.Trunk51.bit (Binary73.Trunk51.oddLabel i) a) = CodeArithmetic.sign (Binary73.F3Point93.pointD fam i (Binary73.F3Point93.eDir pos)))
    (z : pos.Q) (zd : z ∈ Binary73.Leaf50.D U pos.Q) (nz : z ≠ 0) (ne : z ≠ pos.e) :
    (if z = pos.f ∨ z + pos.e = pos.f then (64:ℤ) else 96) ≤
      Binary73.Leaf80054.cosetTotal ch z.val (Binary73.E8T0.eShift pos ch a) := by
  let y := z + pos.e
  have yn : y ≠ 0 := fun h => ne (Subtype.ext (Subtype.ext
    ((CodeArithmetic.add_eq_zero_iff_eq _ _).mp (congrArg (fun x : pos.Q => x.val.val) h))))
  have ye : y ≠ pos.e := fun h => nz (add_right_cancel (h.trans (zero_add pos.e).symm))
  have yd : y ∈ Binary73.Leaf50.D U pos.Q := (Binary73.Leaf50.D U pos.Q).add_mem zd pos.eD
  let A := Binary73.Trunk51.mult ch z.val
  let B := fun j => Binary73.Trunk51.mult ch y.val (j ^^^ a)
  have coeff (i : Fin 8) : Binary73.Trunk51.hat (Binary73.Trunk51.mass ch z.val) (Binary73.Trunk51.oddLabel i) =
        Binary73.Trunk51.hat (fun j => Binary73.Trunk51.mass ch y.val (j ^^^ a)) (Binary73.Trunk51.oddLabel i) ∧
      (Binary73.Trunk51.hat (Binary73.Trunk51.mass ch z.val) (Binary73.Trunk51.oddLabel i) = 2 ∨ Binary73.Trunk51.hat (Binary73.Trunk51.mass ch z.val) (Binary73.Trunk51.oddLabel i) = -2) := by
    have left := (Binary73.F3Transport93.old_laws p fam ⟨z,zd⟩ nz i).2
    have right := (Binary73.F3Transport93.old_laws p fam ⟨y,yd⟩ yn i).2
    have ls := Binary73.E8T0.other_score p fam eight ⟨z,zd⟩ nz ne i
    have rs := Binary73.E8T0.other_score p fam eight ⟨y,yd⟩ yn ye i
    have hadd : (⟨y,yd⟩ : Binary73.Leaf50.D U pos.Q) = ⟨z,zd⟩ + Binary73.F3Point93.eDir pos := rfl
    rw [hadd,map_add,CodeArithmetic.sign_add] at rs
    change Binary73.Trunk51.score (fam.sites i) y = _ at rs
    change Binary73.Trunk51.hat (Binary73.Trunk51.mass ch z.val) (Binary73.Trunk51.oddLabel i) = -2 * Binary73.Trunk51.score (fam.sites i) z at left
    change Binary73.Trunk51.hat (Binary73.Trunk51.mass ch y.val) (Binary73.Trunk51.oddLabel i) = -2 * Binary73.Trunk51.score (fam.sites i) y at right
    rw [Binary73.Trunk51.hat_shift,left,right,ls,rs,aligned i]
    rcases (by decide : ∀ b : CodeArithmetic.F, CodeArithmetic.sign b = 1 ∨ CodeArithmetic.sign b = -1) (Binary73.F3Point93.pointD fam i (Binary73.F3Point93.eDir pos)) with h|h <;>
      rw [h] <;> rcases (by decide : ∀ b : CodeArithmetic.F, CodeArithmetic.sign b = 1 ∨ CodeArithmetic.sign b = -1)
        (Binary73.F3Point93.pointD fam i ⟨z,zd⟩) with v|v <;> rw [v] <;> norm_num
  have dot := Binary73.Trunk51.matching_rows A B (fun i => (coeff i).1) (fun i => (coeff i).2)
  let q := Binary73.Trunk51.qbit z.val.val
  let q' := Binary73.Trunk51.qbit y.val.val
  have non (r : CodeArithmetic.F) (j : Binary73.Trunk51.Label) : 0 ≤ Binary73.Trunk51.alpha r 0 j := by unfold Binary73.Trunk51.alpha; split_ifs <;> decide
  have lower (j : Binary73.Trunk51.Label) : 4 * (Binary73.Trunk51.alpha q 0 j * Binary73.Trunk51.alpha q' 0 (j ^^^ a)) +
        16 * ((A j : ℤ) * B j) ≤
      Binary73.Trunk51.usable (z.val + (Binary73.Trunk51.param ch.a j).val) *
        Binary73.Trunk51.usable (z.val + (Binary73.Trunk51.param ch.a j).val + Binary73.E8T0.eShift pos ch a) := by
    have swap : z.val+(Binary73.Trunk51.param ch.a j).val+Binary73.E8T0.eShift pos ch a = y.val+(Binary73.Trunk51.param ch.a (j^^^a)).val := by
      rw [Binary73.Trunk51.chart_xor]
      change _ = (z.val+pos.e.val)+((Binary73.Trunk51.param ch.a j).val+(Binary73.Trunk51.param ch.a a).val)
      unfold Binary73.E8T0.eShift
      abel
    have n1 : z.val + (Binary73.Trunk51.param ch.a j).val ≠ 0 := fun h =>
      Binary73.Trunk51.nonzero_shift pos.comp z nz _ (congrArg Subtype.val h)
    have n2 : y.val + (Binary73.Trunk51.param ch.a (j^^^a)).val ≠ 0 := fun h =>
      Binary73.Trunk51.nonzero_shift pos.comp y yn _ (congrArg Subtype.val h)
    rw [swap]
    simp only [Binary73.Trunk51.usable,if_neg n1,if_neg n2,Binary73.Trunk51.surplus,Submodule.coe_add,
      Binary73.Trunk51.weight_split p ch pos.comp z nz 0 (Binary73.Trunk51.zero_phase p ch pos z zd),
      Binary73.Trunk51.weight_split p ch pos.comp y yn 0 (Binary73.Trunk51.zero_phase p ch pos y yd)]
    change _ ≤ (34+2*Binary73.Trunk51.alpha q 0 j+4*(A j : ℤ)-34) *
      (34+2*Binary73.Trunk51.alpha q' 0 (j^^^a)+4*(B j : ℤ)-34)
    nlinarith only [mul_nonneg (non q j) (Int.natCast_nonneg (B j)),
      mul_nonneg (non q' (j^^^a)) (Int.natCast_nonneg (A j))]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => lower j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  change _ ≤ Binary73.Leaf80054.cosetTotal ch z.val (Binary73.E8T0.eShift pos ch a) at h
  have one (t : pos.Q) (td : t ∈ Binary73.Leaf50.D U pos.Q) (tn : t ≠ 0) (tf : t ≠ pos.f) :
      Binary73.Trunk51.qbit t.val.val = 1 :=
    (by decide : ∀ b : CodeArithmetic.F, b ≠ 0 → b = 1) _ (fun hz =>
      ((pos.zeroSet t td).mp ((Binary73.Trunk51.qzero p t.val).mp hz)).elim tn tf)
  by_cases special : z = pos.f ∨ z + pos.e = pos.f
  · rw [if_pos special]
    have h0 := Finset.sum_nonneg (s := (Finset.univ : Finset Binary73.Trunk51.Label))
      (fun j _ => mul_nonneg (non q j) (non q' (j^^^a)))
    omega
  · rw [if_neg special]
    have a1 : q = 1 := one z zd nz (fun eq => special (Or.inl eq))
    have b1 : q' = 1 := one y yd yn (fun eq => special (Or.inr eq))
    have overlap := (by decide +kernel : ∀ k : Binary73.Trunk51.Label,
      8 ≤ ∑ j, Binary73.Trunk51.alpha 1 0 j * Binary73.Trunk51.alpha 1 0 (j^^^k)) a
    rw [a1,b1] at h
    omega
end

#check Binary73.E8T0.row_product

#print axioms Binary73.E8T0.row_product

end Binary73.E8T0

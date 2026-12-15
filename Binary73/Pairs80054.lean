import Binary73.Peak80054

namespace Binary73.Leaf80054
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

private theorem q_one {pos : Position C U} (p : Parent C U) (z : pos.Q)
    (zd : z ∈ D U pos.Q) (nz : z ≠ 0) (nf : z ≠ pos.f) : qbit z.val.val = 1 :=
  (by decide : ∀ t : F,t≠0 → t=1) _ (fun eq =>
    ((pos.zeroSet z zd).mp ((qzero p z.val).mp eq)).elim nz nf)

/-- This includes the exceptional direction e, whose outer weight is eight. -/
theorem unit_score {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (eight : tally fam.tag .F = 8) (z : pos.Q)
    (zd : z∈D U pos.Q) (nz : z≠0) (nf : z≠pos.f) (i : Fin 8) :
    score (fam.sites i) z = 1 ∨ score (fam.sites i) z = -1 := by
  have tagF := all_F fam eight i
  have hF : Fclass (fam.sites i) pos.f := (fam.exactClass i .F).mpr tagF
  have nn : ¬ normal (fam.sites i) z := fun hz => nz (hF.1 z hz)
  have nm : ¬ minority (fam.sites i) z := by
    intro hz
    have bounds := physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)
    rcases bounds.minorities z zd hz with he|hf
    · have hE : Eclass (fam.sites i) pos.e := ⟨hF.1,he ▸ hz⟩
      have tagE := (fam.exactClass i .E).mp hE
      rw [tagF] at tagE
      cases tagE
    · exact nf hf
  obtain ⟨ls,normalScore,minorScore⟩ := five_scores (values (fam.sites i) z)
  have no5 := normalScore.not.mp nn
  have no3 := minorScore.not.mp nm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ls
  unfold score
  omega

/-- The odd Fourier equations are independent of the outer weight; the latter
    occurs only in the constant coefficient of the row equations. -/
private theorem odd_hat {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (z : pos.Q) (zd : z∈D U pos.Q) (nz : z≠0) (nf : z≠pos.f) (i : Fin 8) :
    hat (mass ch z.val) (oddLabel i) = -2 * score (fam.sites i) z := by
  have od := (odd_reads_label ch i 1).symm.trans (odd_one ch i)
  have h := (row_equations p ch pos.comp z nz 0 (zero_phase p ch pos z zd)
    (odd ch.a i) (oddLabel i) (odd_reads_label ch i) od).2
  rw [q_one (pos:=pos) p z zd nz nf,(alpha_zero _ od).2.2.2,block_sum_sites _ _ (fam.blocks i) z] at h
  change 0 + 2 * hat (mass ch z.val) (oddLabel i) = -4 * score (fam.sites i) z at h
  omega



theorem aligned_coefficients {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (eight : tally fam.tag .F = 8) (a : Label)
    (zeros : ∀ i, oneZero (onSites (shifted pos ch a) (fam.sites i)))
    (z : pos.Q) (zd : z∈D U pos.Q) (nz : z≠0) (nf : z≠pos.f) (i : Fin 8) :
    hat (mass ch z.val) (oddLabel i) =
      hat (fun j => mass ch (z+pos.f).val (j^^^a)) (oddLabel i) ∧
    (hat (mass ch z.val) (oddLabel i)=2 ∨ hat (mass ch z.val) (oddLabel i)= -2) := by
  have np : z+pos.f≠0 := fun h => nf (Subtype.ext (Subtype.ext
    ((add_eq_zero_iff_eq _ _).mp (congrArg (fun x : pos.Q => x.val.val) h))))
  have pd := (D U pos.Q).add_mem zd pos.fD
  have nfp : z+pos.f≠pos.f := fun h => nz (add_right_cancel (h.trans (zero_add pos.f).symm))
  have hs := unit_score p fam eight z zd nz nf i
  have hp := unit_score p fam eight (z+pos.f) pd np nfp i
  have frow := (one_zero_iff fam a i).mp (zeros i)
  have m : score (fam.sites i) z = sign (bit (oddLabel i) a) * score (fam.sites i) (z+pos.f) :=
    score_match (values (fam.sites i) z) (values (fam.sites i) pos.f) _ frow hs hp
  have left := odd_hat p fam z zd nz nf i
  constructor
  · rw [hat_shift,left,odd_hat p fam (z+pos.f) pd np nfp i,m]; ring
  · rw [left]; rcases hs with h|h <;> omega

/-- One ordered coset contributes at least 96 in the w-34 scale, including
    either orientation of the pair containing e. -/
theorem row_product {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (eight : tally fam.tag .F = 8) (a : Label)
    (zeros : ∀ i, oneZero (onSites (shifted pos ch a) (fam.sites i)))
    (z : pos.Q) (zd : z∈D U pos.Q) (nz : z≠0) (nf : z≠pos.f) :
    96 ≤ ∑ j : Label, usable (z.val+(param ch.a j).val) *
      usable (z.val+(param ch.a j).val+shifted pos ch a) := by
  let y := z+pos.f
  have np : y≠0 := fun h => nf (Subtype.ext (Subtype.ext
    ((add_eq_zero_iff_eq _ _).mp (congrArg (fun x : pos.Q => x.val.val) h))))
  have pd : y∈D U pos.Q := (D U pos.Q).add_mem zd pos.fD
  have nfp : y≠pos.f := fun h => nz (add_right_cancel (h.trans (zero_add pos.f).symm))
  have Aw := weight_split p ch pos.comp z nz 0 (zero_phase p ch pos z zd)
  have Bw := weight_split p ch pos.comp y np 0 (zero_phase p ch pos y pd)
  have qz := q_one (pos:=pos) p z zd nz nf
  have qy := q_one (pos:=pos) p y pd np nfp
  let A := mult ch z.val
  let B := fun j => mult ch y.val (j^^^a)
  have coeff := aligned_coefficients p fam eight a zeros z zd nz nf
  have product := matching_rows A B (fun i => (coeff i).1) (fun i => (coeff i).2)
  have lower (j : Label) : 4*(alpha 1 0 j*alpha 1 0 (j^^^a))+16*((A j:ℤ)*B j) ≤
      usable (z.val+(param ch.a j).val)*usable (z.val+(param ch.a j).val+shifted pos ch a) := by
    have swap : z.val+(param ch.a j).val+shifted pos ch a = y.val+(param ch.a (j^^^a)).val := by
      rw [chart_xor]; change _=(z.val+pos.f.val)+((param ch.a j).val+(param ch.a a).val)
      unfold shifted; abel
    rw [swap]
    have n1 : z.val+(param ch.a j).val ≠ 0 := fun h => nonzero_shift pos.comp z nz _ (congrArg Subtype.val h)
    have n2 : y.val+(param ch.a (j^^^a)).val ≠ 0 := fun h => nonzero_shift pos.comp y np _ (congrArg Subtype.val h)
    simp only [usable,if_neg n1,if_neg n2,surplus,Submodule.coe_add,Aw,Bw,qz,qy]
    have hA : mass ch z.val j=(A j:ℤ) := rfl
    have hB : mass ch y.val (j^^^a)=(B j:ℤ) := rfl
    rw [hA,hB]
    have non (x : Label) : 0 ≤ alpha 1 0 x := by unfold alpha; split_ifs <;> decide
    nlinarith only [mul_nonneg (non j) (Int.natCast_nonneg (B j)),
      mul_nonneg (non (j^^^a)) (Int.natCast_nonneg (A j))]
  have overlap := (by decide +kernel : ∀ a : Label, 8 ≤ ∑ j, alpha 1 0 j*alpha 1 0 (j^^^a)) a
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lower j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  omega

end
end Binary73.Leaf80054
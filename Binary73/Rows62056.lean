import Binary73.Packing62056

namespace Binary73.Leaf62056
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open Leaf80054 (shifted onSites site_bits)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

private theorem parseval_cross (d b : Fin 8 → ℤ) :
    8*(∑ x,d x*b x)=∑ i,transform d i*transform b i := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ x, (∑ i,chi i x*transform d i)*b x := by
      apply Finset.sum_congr rfl; intro x _; rw [inverse]; ring
    _ = ∑ i, ∑ x,(chi i x*b x)*transform d i := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intros; ring
    _ = _ := by
      apply Finset.sum_congr rfl; intro i _
      rw [←Finset.sum_mul]; exact mul_comm (transform b i) (transform d i)



theorem odd_dot_bound (A B : Label → Nat) :
    (∑ i,hat (fun j => (A j:ℤ)) (oddLabel i)*hat (fun j => (B j:ℤ)) (oddLabel i))
      ≤ 8*∑ j,(A j:ℤ)*B j := by
  simp_rw [odd_transform,←parseval_cross]
  refine mul_le_mul_of_nonneg_left ?_ (by decide : (0:ℤ)≤8)
  rw [split16 (fun j => (A j:ℤ)*B j)]
  apply Finset.sum_le_sum; intro x _
  unfold difference
  nlinarith only [mul_nonneg (Int.natCast_nonneg (A (evenIndex x))) (Int.natCast_nonneg (B (oddIndex x))),
    mul_nonneg (Int.natCast_nonneg (A (oddIndex x))) (Int.natCast_nonneg (B (evenIndex x)))]

private theorem odd_hat {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (z : pos.Q) (zd : z∈D U pos.Q) (nz : z≠0) (nf : z≠pos.f) (i : Fin 8) :
    hat (mass ch z.val) (oddLabel i)= -2*score (fam.sites i) z := by
  have q : qbit z.val.val=1 := (by decide : ∀ t : F,t≠0 → t=1) _ (fun eq =>
    ((pos.zeroSet z zd).mp ((qzero p z.val).mp eq)).elim nz nf)
  have od := (odd_reads_label ch i 1).symm.trans (odd_one ch i)
  have h := (row_equations p ch pos.comp z nz 0 (zero_phase p ch pos z zd)
    (odd ch.a i) (oddLabel i) (odd_reads_label ch i) od).2
  rw [q,(alpha_zero _ od).2.2.2,block_sum_sites _ _ (fam.blocks i) z] at h
  change 0+2*hat (mass ch z.val) (oddLabel i) = -4*score (fam.sites i) z at h
  omega

private theorem fe_tags {pos : Position C U} {ch : Chart C U} (fam : Family pos ch)
    (noneT : tally fam.tag .T=0) (i : Fin 8) : fam.tag i=.F ∨ fam.tag i=.E := by
  have empty : (Finset.univ.filter (fun i => fam.tag i=.T))=∅ := Finset.card_eq_zero.mp noneT
  cases h : fam.tag i with
  | F => exact Or.inl rfl
  | E => exact Or.inr rfl
  | T =>
    have mem : i∈Finset.univ.filter (fun i => fam.tag i=.T) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [empty] at mem
    exact False.elim (Finset.notMem_empty i mem)

/-- On these two kinds of blocks, |S(z)|=3 exactly for the exceptional
    direction e on an E block. This also treats e on an F block. -/
theorem score_size {pos : Position C U} {ch : Chart C U} (p : Parent C U) (fam : Family pos ch)
    (noneT : tally fam.tag .T=0) (i : Fin 8) (z : pos.Q)
    (zd : z∈D U pos.Q) (nz : z≠0) (nf : z≠pos.f) :
    |score (fam.sites i) z| = if fam.tag i=.E ∧ z=pos.e then 3 else 1 := by
  obtain ⟨ls,n,m⟩ := five_scores (values (fam.sites i) z)
  have dim : fullDim (fam.sites i) pos.Q := by
    rcases fe_tags fam noneT i with f|e
    · exact ((fam.exactClass i .F).mpr f).1
    · exact ((fam.exactClass i .E).mpr e).1
  have nn : ¬ normal (fam.sites i) z := fun h => nz (dim z h)
  have no5 := n.not.mp nn
  by_cases special : fam.tag i=.E ∧ z=pos.e
  · rw [if_pos special]
    have minE : minority (fam.sites i) pos.e := ((fam.exactClass i .E).mpr special.1).2
    have mz : minority (fam.sites i) z := special.2.symm ▸ minE
    rcases m.mp mz with h|h <;> unfold score <;> rw [h] <;> norm_num
  · rw [if_neg special]
    have nm : ¬minority (fam.sites i) z := by
      intro hz
      rcases (physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)).minorities z zd hz with ze|zf
      · exact special ⟨(fam.exactClass i .E).mp ⟨dim,ze ▸ hz⟩,ze⟩
      · exact nf zf
    have no3 := m.not.mp nm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ls
    unfold score
    have unit : (∑ j,sign (values (fam.sites i) z j))=1 ∨
      (∑ j,sign (values (fam.sites i) z j))= -1 := by omega
    rcases unit with h|h <;> rw [h] <;> norm_num

private def s5 (x : Word 5) : ℤ := ∑ j,sign (x j)
private def zeros5 (y : Word 5) (r : F) := (Finset.univ.filter (fun j => y j+r=0)).card
private theorem one_zero : ∀ (x y : Word 5) (r : F), zeros5 y r=1 →
    |s5 x|=1 → |s5 (x+y)|=1 → s5 x*(sign r*s5 (x+y))=1 := by decide +kernel
private theorem two_zeros : ∀ (x y : Word 5) (r : F), zeros5 y r=2 → |s5 (x+y)|=1 →
    (|s5 x|=1 → s5 x*(sign r*s5 (x+y))= -1) ∧
    (|s5 x|=3 → s5 x*(sign r*s5 (x+y))=3) := by decide +kernel

/-- Per-block contribution before the factor one half. -/
private theorem block_product {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (noneT : tally fam.tag .T=0) (a : Label) (pk : F6.Peak fam a)
    (b : RowPacking pos) (z : pos.Q) (hz : z∈b.leaders) (i : Fin 8) :
    score (fam.sites i) z*(sign (bit (oddLabel i) a)*score (fam.sites i) (z+pos.f)) =
      if fam.tag i=.F then 1 else if z=pos.e then 3 else -1 := by
  obtain ⟨zd,nz,nf⟩ := b.regular z hz
  have yn := mt (q_zero z pos.f).mp nf
  have yf := mt (q_self z pos.f).mp nz
  have ye : z+pos.f≠pos.e := fun eq => b.separate z hz (eq.symm ▸ b.special)
  have L := score_size p fam noneT i z zd nz nf
  have R := score_size p fam noneT i (z+pos.f) ((D U pos.Q).add_mem zd pos.fD) yn yf
  simp only [ye,and_false,if_false] at R
  let x := values (fam.sites i) z
  let y := values (fam.sites i) pos.f
  let r := bit (oddLabel i) a
  change |s5 (x+y)|=1 at R
  change |s5 x|=_ at L
  have h := pk.2.2 i
  rw [site_bits fam a i] at h
  change zeros5 y r = _ at h
  change s5 x*(sign r*s5 (x+y))=_
  rcases fe_tags fam noneT i with f|e
  · simp [f] at L h ⊢; exact one_zero x y r h L R
  · simp [e] at h ⊢
    have rule := two_zeros x y r h R
    by_cases ze : z=pos.e
    · rw [if_pos ze]; exact rule.2 (by simpa [e,ze] using L)
    · rw [if_neg ze]; exact rule.1 (by simpa [e,ze] using L)

theorem row_lower {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (six : tally fam.tag .F=6) (noneT : tally fam.tag .T=0)
    (a : Label) (pk : F6.Peak fam a) (b : RowPacking pos) (z : pos.Q) (hz : z∈b.leaders) :
    (if z=pos.e then (6:ℤ) else 2) ≤ rowSum ch z (shifted pos ch a) := by
  let y := z+pos.f
  let A := mult ch z.val
  let B := fun j => mult ch y.val (j^^^a)
  let l (i : Fin 8) := if fam.tag i=.F then (1:ℤ) else 0
  let v : ℤ := if z=pos.e then 3 else -1
  have sl : (∑ i,l i)=6 := by
    change (∑ i : Fin 8, if fam.tag i=.F then (1:ℤ) else 0)=6
    rw [Finset.sum_boole]; exact_mod_cast six
  obtain ⟨zd,nz,nf⟩ := b.regular z hz
  have one (i : Fin 8) : hat (fun j => (A j:ℤ)) (oddLabel i)*hat (fun j => (B j:ℤ)) (oddLabel i)
      = 4*v+(4*(1-v))*l i := by
    change hat (mass ch z.val) _*hat (fun j => mass ch y.val (j^^^a)) _=_
    rw [hat_shift,odd_hat p fam z zd nz nf i,
      odd_hat p fam y ((D U pos.Q).add_mem zd pos.fD) (mt (q_zero z _).mp nf) (mt (q_self z _).mp nz) i]
    have t := block_product p fam noneT a pk b z hz i
    change score _ z*(sign _*score _ y)=_ at t
    calc
      _ = 4*(score (fam.sites i) z*(sign (bit (oddLabel i) a)*score (fam.sites i) y)) := by ring
      _ = _ := by rw [t]; by_cases ze : z=pos.e <;> by_cases f : fam.tag i=.F <;> norm_num [l,v,ze,f]
  have lin : (∑ i : Fin 8, (4*(1-v))*l i) = (4*(1-v))*6 := by
    rw [←Finset.mul_sum,sl]
  have bound := odd_dot_bound A B
  simp_rw [one] at bound
  rw [Finset.sum_add_distrib,lin,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at bound
  have rs : rowSum ch z (shifted pos ch a)=∑ j,(A j:ℤ)*B j := by
    unfold rowSum; apply Finset.sum_congr rfl; intro j _
    unfold pairTerm; rw [point_shift]; rfl
  rw [rs]
  by_cases ze : z=pos.e <;> simp [v,ze] at bound ⊢ <;> omega

end
end Binary73.Leaf62056

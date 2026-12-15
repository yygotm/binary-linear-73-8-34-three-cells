import Binary73.F6Upper57
import Binary73.Rows62056

namespace Binary73.F6Excl58
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open Leaf62056 (RowPacking packing_exists q_zero q_self rowSum pairTerm term_nonneg
  point point_shift odd_dot_bound packing_le_pi pairPi)
open Leaf80054 (shifted site_bits)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- For an ordinary direction the same row equations give its eight odd
    coefficients and eight unit sign sums, independently of the block types. -/
private theorem ordinary_data {pos : Position C U} {ch : Chart C U}
    (p : Parent C U) (fam : Family pos ch) (z : pos.Q) (zd : z∈D U pos.Q)
    (nz : z≠0) (nf : z≠pos.f) (ne : z≠pos.e) :
    (∀ i, hat (mass ch z.val) (oddLabel i) = -2*score (fam.sites i) z) ∧
    (∀ i, score (fam.sites i) z=1 ∨ score (fam.sites i) z= -1) := by
  have out := ordinary_outer p ch pos.comp pos.e pos.eight z nz ne
  have q : qbit z.val.val=1 := (by decide : ∀ t : F, t≠0 → t=1) _ (fun h =>
    ((pos.zeroSet z zd).mp ((qzero p z.val).mp h)).elim nz nf)
  obtain ⟨coeff,_,unit,_⟩ := ordinary_D_row p ch pos.comp pos.aligned z nz zd out
    fam.sites fam.blocks
  exact ⟨coeff,unit q⟩

private def signSum (w : Word 5) : ℤ := ∑ j,sign (w j)
private def zeroCount (y : Word 5) (r : F) : Nat :=
  (Finset.univ.filter (fun j => y j+r=0)).card

/-- x reads the ordinary row, y reads f, and r is the bit of the shift.
    Only the number of zeros in the shifted five sites is used. -/
private theorem five_product : ∀ (x y : Word 5) (r : F),
    (signSum x=1 ∨ signSum x= -1) →
    (signSum (x+y)=1 ∨ signSum (x+y)= -1) →
    (zeroCount y r=1 → signSum x*(sign r*signSum (x+y))=1) ∧
    (zeroCount y r=2 → signSum x*(sign r*signSum (x+y))= -1) := by
  decide +kernel

/-- One ordinary leader already accounts for two units of the unordered
    k-product sum. No hypothesis on the E/T split is needed. -/
theorem ordinary_row_two {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (six : tally fam.tag .F=6) (a : Label) (pk : F6.Peak fam a)
    (b : RowPacking pos) (z : pos.Q) (hz : z∈b.leaders) (ze : z≠pos.e) :
    2 ≤ rowSum ch z (shifted pos ch a) := by
  let y := z+pos.f
  obtain ⟨zd,nz,nf⟩ := b.regular z hz
  have yd : y∈D U pos.Q := (D U pos.Q).add_mem zd pos.fD
  have yn : y≠0 := mt (q_zero z pos.f).mp nf
  have yf : y≠pos.f := mt (q_self z pos.f).mp nz
  have ye : z+pos.f≠pos.e := fun eq => b.separate z hz (eq.symm ▸ b.special)
  obtain ⟨left,unitL⟩ := ordinary_data p fam z zd nz nf ze
  obtain ⟨right,unitR⟩ := ordinary_data p fam y yd yn yf ye
  let A := mult ch z.val
  let B := fun j => mult ch y.val (j^^^a)
  let l (i : Fin 8) : ℤ := if fam.tag i=.F then 1 else 0
  have count : (∑ i,l i)=6 := by
    change (∑ i : Fin 8, if fam.tag i=.F then (1:ℤ) else 0)=6
    rw [Finset.sum_boole]; exact_mod_cast six
  have coeff (i : Fin 8) :
      hat (fun j => (A j:ℤ)) (oddLabel i)*hat (fun j => (B j:ℤ)) (oddLabel i) =
        8*l i-4 := by
    let x := values (fam.sites i) z
    let fbits := values (fam.sites i) pos.f
    let r := bit (oddLabel i) a
    have rule := five_product x fbits r (unitL i) (unitR i)
    have zeros := pk.2.2 i
    rw [site_bits fam a i] at zeros
    change zeroCount fbits r = (if fam.tag i=.F then 1 else 2) at zeros
    have prod : score (fam.sites i) z * (sign r * score (fam.sites i) y) =
        (if fam.tag i=.F then 1 else -1) := by
      change signSum x*(sign r*signSum (x+fbits))=_
      by_cases tagF : fam.tag i=.F
      · rw [if_pos tagF] at zeros ⊢
        exact rule.1 zeros
      · rw [if_neg tagF] at zeros ⊢
        exact rule.2 zeros
    change hat (mass ch z.val) _*hat (fun j => mass ch y.val (j^^^a)) _=_
    rw [hat_shift,left i,right i]
    calc
      _ = 4*(score (fam.sites i) z*(sign r*score (fam.sites i) y)) := by dsimp only [r]; ring
      _ = _ := by rw [prod]; by_cases tagF : fam.tag i=.F <;> norm_num [l,tagF]
  have bound := odd_dot_bound A B
  simp_rw [coeff] at bound
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,count,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  have rs : rowSum ch z (shifted pos ch a)=∑ j,(A j:ℤ)*B j := by
    unfold rowSum; apply Finset.sum_congr rfl; intro j _
    unfold pairTerm; rw [point_shift]; rfl
  rw [rs]
  omega

/-- Choose a leader other than e among the three. All other row sums
    are nonnegative in precisely the same packing. -/
theorem local_two {pos : Position C U} {ch : Chart C U} (cell : Intrinsic.Cell C U 34)
    (fam : Family pos ch) (six : tally fam.tag .F=6) (a : Label) (pk : F6.Peak fam a) :
    2 ≤ pairPi (shifted pos ch a) := by
  obtain ⟨b⟩ := packing_exists cell pos
  have other : ∃ z∈b.leaders, z≠pos.e := by
    by_contra missing
    have sub : b.leaders ⊆ {pos.e} := by
      intro z hz
      apply Finset.mem_singleton.mpr
      by_contra ne
      exact missing ⟨z,hz,ne⟩
    have h := Finset.card_le_card sub
    rw [b.three,Finset.card_singleton] at h
    omega
  obtain ⟨z,hz,ze⟩ := other
  let c := shifted pos ch a
  have nonneg (v : pos.Q) : 0 ≤ rowSum ch v c :=
    Finset.sum_nonneg (fun j _ => term_nonneg c (point ch v j))
  exact (ordinary_row_two (cell_iff.mp cell).1 fam six a pk b z hz ze).trans
    ((Finset.single_le_sum (f:=fun v : pos.Q => rowSum ch v c) (fun v _ => nonneg v) hz).trans
      (packing_le_pi ch a b))

/-- Combine both estimates before forgetting the single physical peak witness. -/
private theorem peak_contradiction (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    {pos : Position C U} {ch : Chart C U} (fam : Family pos ch)
    (six : tally fam.tag .F=6) (a : Label) (pk : F6.Peak fam a) : False := by
  have lo := local_two cell fam six a pk
  have hi := F6Upper57.upper_at_peak heavy cell pk
  omega

theorem excludes_leaf611 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 6 1 1 := by
  intro leaf
  obtain ⟨ch,fam,six,_,_,a,pk⟩ := F6.peak_of_leaf heavy cell pos leaf
  exact peak_contradiction heavy cell fam six a pk

theorem excludes_leaf602 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 6 0 2 := by
  intro leaf
  obtain ⟨ch,fam,six,_,_,a,pk⟩ := F6.peak_of_leaf heavy cell pos leaf
  exact peak_contradiction heavy cell fam six a pk

#check excludes_leaf611
#check excludes_leaf602
#print axioms ordinary_row_two
#print axioms local_two
#print axioms excludes_leaf611
#print axioms excludes_leaf602

end
end Binary73.F6Excl58

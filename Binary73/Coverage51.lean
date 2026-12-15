import Binary73.Quintets51
import Binary73.Cuts51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

theorem occurrences (k : Label → Nat) (total : (∑ i,k i)=8) :
    ∃ pts : Fin 8 → Word 4, ∀ m, signedPts pts m = hat (fun i => (k i : ℤ)) m := by
  let V := Sigma (fun i : Label => Fin (k i))
  have card : Fintype.card V=8 := by simpa [V] using total
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun j => smallWord (e j).1,?_⟩
  intro m
  unfold signedPts
  change (∑ j : Fin 8, (fun x : V => sign (lin m (smallWord x.1))) (e j))=_
  trans ∑ x : V, sign (lin m (smallWord x.1))
  · exact e.sum_comp (fun x : V => sign (lin m (smallWord x.1)))
  rw [Fintype.sum_sigma]
  simp [hat,lin_dot,bit]

theorem odd_reads_label (ch : Chart C U) (i : Fin 8) (j : Label) :
    odd ch.a i (param ch.a j)=bit (oddLabel i) j := by
  change lin (oddLabel i) (ch.a.symm (ch.a (smallWord j)))=_
  rw [LinearEquiv.symm_apply_apply,lin_dot]; rfl

theorem minority_tag (pos : Position C U) (ch : Chart C U) (fam : Family pos ch) (i : Fin 8) :
    minority (fam.sites i) pos.f ↔ fam.tag i = .F := by
  constructor
  · intro h
    cases hk : fam.tag i with
    | F => rfl
    | E =>
      have e : Eclass (fam.sites i) pos.e := (fam.exactClass i .E).mpr hk
      exact hk.symm.trans ((fam.exactClass i .F).mp ⟨e.1,h⟩)
    | T =>
      have t : Tclass (fam.sites i) pos.e U := (fam.exactClass i .T).mpr hk
      exact False.elim (t.2 pos.f pos.fD h)
  · intro h
    exact ((fam.exactClass i .F).mpr h).2

/-- Actual f row, with multiplicities determined by the weights in f+U. -/
theorem physical_cut_count (p : Parent C U) (pos : Position C U) (ch : Chart C U) (fam : Family pos ch) :
    ∃ pts : Fin 8 → Word 4, tally fam.tag .F = hits (affineEval pts) := by
  have zero : qbit pos.f.val.val=0 := (qzero p pos.f.val).mpr ((pos.zeroSet _ pos.fD).mpr (Or.inr rfl))
  have b := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  have atI (i : Fin 8) := row_equations p ch pos.comp pos.f pos.fn 0 (zero_phase p ch pos pos.f pos.fD)
    (odd ch.a i) (oddLabel i) (odd_reads_label ch i) ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  have total := (atI 0).1
  have a := (alpha_zero (oddLabel 0) ((odd_reads_label ch 0 1).symm.trans (odd_one ch 0))).1
  rw [b,zero,a] at total
  let k (i : Label) := (wt (pos.f.val.val+(param ch.a i).val.val)-34)/4
  have hk : (∑ i,(k i:ℤ))=8 := by change (∑ i,mass ch pos.f.val i)=8; omega
  have kn : (∑ i,k i)=8 := by exact_mod_cast hk
  obtain ⟨pts,hpts⟩ := occurrences k kn
  have coeff (i : Fin 8) : signedPts pts (oddLabel i) = -2*∑ j, sign (values (fam.sites i) pos.f j) := by
    have h := (atI i).2
    rw [zero,(alpha_zero _ ((odd_reads_label ch i 1).symm.trans (odd_one ch i))).2.2.1,
      block_sum_sites _ _ (fam.blocks i) pos.f] at h
    rw [hpts]
    change hat (mass ch pos.f.val) (oddLabel i) = _
    omega
  have values6 (i : Fin 8) : signedPts pts (oddLabel i)=2 ∨ signedPts pts (oddLabel i)= -2 ∨ isSix (signedPts pts (oddLabel i)) := by
    have h := (five_scores (values (fam.sites i) pos.f)).1
    have nn := (physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)).normals pos.f
    have notNormal : ¬normal (fam.sites i) pos.f := fun hn => (nn hn).elim pos.fn (Ne.symm pos.ne)
    have sc := (five_scores (values (fam.sites i) pos.f)).2.1.not.mp notNormal
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rw [coeff]; unfold isSix; omega
  refine ⟨pts,?_⟩
  rw [hits_odd_only pts values6,tally,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have mi := (five_scores (values (fam.sites i) pos.f)).2.2
  have mt := minority_tag pos ch fam i
  change minority (fam.sites i) pos.f ↔ _ at mi
  have iff : fam.tag i=.F ↔ isSix (signedPts pts (oddLabel i)) := by
    rw [←mt,mi,coeff]; unfold isSix; omega
  simp only [iff]

theorem physical_equation_two (p : Parent C U) (pos : Position C U) (ch : Chart C U) (fam : Family pos ch) :
    ∃ r j : Nat, r≤4 ∧ j≤r ∧ tally fam.tag .F = 2^(4-r)*j := by
  obtain ⟨pts,eq⟩ := physical_cut_count p pos ch fam
  rw [eq]; exact incidence_eq_two pts

def triangle : Finset (Fin 9 × Fin 9) := Finset.univ.filter (fun x => x.1.val + x.2.val ≤ 8)
def allowed := triangle.filter (fun x => x.1.val ≠ 5 ∧ x.1.val ≠ 7)

theorem size_triangle : triangle.card=45 ∧ allowed.card=39 := by decide +kernel

theorem physical_no_five_seven (p : Parent C U) (pos : Position C U) {nF nE nT : Nat}
    (leaf : AtLeaf pos nF nE nT) : nF≠5 ∧ nF≠7 := by
  obtain ⟨ch,fam,rfl,_,_⟩ := leaf
  obtain ⟨r,j,hr,hj,eq⟩ := physical_equation_two p pos ch fam
  exact no_five_seven hr hj eq

theorem covers39 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ∃ k ∈ allowed, AtLeaf pos k.1.val (8-k.1.val-k.2.val) k.2.val := by
  obtain ⟨nF,nE,nT,total,leaf⟩ := tessellate heavy cell pos
  obtain ⟨h5,h7⟩ := physical_no_five_seven (cell_iff.mp cell).1 pos leaf
  refine ⟨(⟨nF,by omega⟩,⟨nT,by omega⟩),?_,?_⟩
  · simp [allowed,triangle,h5,h7]; omega
  · simpa only [show 8-nF-nT=nE by omega] using leaf

/-- The full parent target before elimination of the exceptional branches. -/
def ParentCoverage : Prop := Heavy71 → ∀ (C : BinaryCode 73) (U : Submodule F C),
  Parent C U → ∃ (pos : Position C U) (k : Fin 9 × Fin 9),
    Intrinsic.sIndex U=1 ∧ k∈allowed ∧ AtLeaf pos k.1.val (8-k.1.val-k.2.val) k.2.val
end
end Binary73.Trunk51

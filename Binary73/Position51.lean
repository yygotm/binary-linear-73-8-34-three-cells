import Binary73.Rows51
import Binary73.Parent
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}



def Aligned (U Q : Submodule F C) := ∀ z ∈ D U Q, Intrinsic.evalOn U z.val = 0

/-- The distinguished directions before any physical block is classified. -/
structure Position (C : BinaryCode 73) (U : Submodule F C) where
  Q : Submodule F C
  comp : IsCompl U Q
  aligned : Aligned U Q
  e : Q
  f : Q
  eight : outer U e.val = 8
  eD : e ∈ D U Q
  fD : f ∈ D U Q
  fn : f ≠ 0
  ne : e ≠ f
  zeroSet : ∀ z ∈ D U Q, wt z.val.val % 4 = 0 ↔ z=0 ∨ z=f

theorem outer_flip (p : Parent C U) (e : Q) (eight : outer U e.val = 8) (z : Q) :
    outer U (z+e).val + outer U z.val = 8 := by
  let S := (Intrinsic.support U)ᶜ
  have all : S.filter (fun j => e.val.val j≠0) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by change (Intrinsic.support U)ᶜ.card ≤ outer U e.val; rw [support_size p,eight])
  have en (j) (hj : j ∈ S) : e.val.val j=1 :=
    (by decide : ∀ t : F, t≠0 → t=1) _ ((Finset.mem_filter.mp (all.symm ▸ hj : j ∈ S.filter _)).2)
  have eq : S.filter (fun j => (z+e).val.val j ≠ 0) = S.filter (fun j => ¬z.val.val j ≠ 0) := by
    apply Finset.filter_congr
    intro j hj
    change z.val.val j+e.val.val j≠0 ↔ _
    rw [en j hj]
    exact (by decide : ∀ t : F, t+1≠0 ↔ ¬t≠0) _
  change (S.filter _).card + (S.filter _).card = _
  rw [eq,add_comm,Finset.card_filter_add_card_filter_not]
  exact support_size p

theorem odd_card (p : Parent C U) (ch : Chart C U) (l : Module.Dual F U) (hl : l (param ch.a 1)=1) :
    (block l).card=5 := by
  obtain ⟨sp⟩ := spectrum_exists p
  have eq : param ch.a 1 = sp.v := by
    have ww := ch.w 1
    have h := sp.profile (param ch.a 1)
    change wt _=40 at ww
    by_contra ne
    rw [ww,if_neg ne] at h
    split_ifs at h <;> omega
  exact odd_block_five p sp l (eq ▸ hl)

theorem minimum_outer (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (z : Q) (zn : z≠0) :
    4 ≤ outer U z.val := by
  let l := odd ch.a 0
  have od : l (param ch.a 1)=1 := by
    change odd ch.a 0 (ch.a (smallWord 1))=1
    rw [show smallWord 1=Pi.single 0 1 by decide, odd_reads]; decide
  obtain ⟨s,hs⟩ := sites_of_card (odd_card p ch l od)
  obtain ⟨m,_,hm⟩ := coset_form p ch z.val
  have b := (score_bound p ch hc z zn m hm l od s hs).1
  have neq : outer U z.val ≠ 3 := p.outside z.val
  omega

theorem ordinary_outer (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (e : Q)
    (he : outer U e.val=8) (z : Q) (zn : z≠0) (ne : z≠e) : outer U z.val=4 := by
  have h : z+e≠0 := by intro eq; exact ne (Subtype.ext (Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg (fun t : Q => t.val.val) eq))))
  have := minimum_outer p ch hc (z+e) h
  have := minimum_outer p ch hc z zn
  have := outer_flip p e he z
  omega

theorem orthogonal_phase (p : Parent C U) (ch : Chart C U) (z : C)
    (orth : Intrinsic.evalOn U z=0) (i : Label) :
    qbit (z.val+(param ch.a i).val.val) = qbit z.val+qLabel i+bit 0 i := by
  rw [qbit_add p z (param ch.a i).val,bit_zero,add_zero]
  have hv : dot z.val (param ch.a i).val.val=0 := DFunLike.congr_fun orth _
  rw [hv,add_zero]; simp [qbit,qLabel,ch.w]

theorem zero_phase (p : Parent C U) (ch : Chart C U) (pos : Position C U) (z : pos.Q)
    (hz : z ∈ D U pos.Q) (i : Label) :
    qbit (z.val.val+(param ch.a i).val.val) = qbit z.val.val+qLabel i+bit 0 i :=
  orthogonal_phase p ch z.val (pos.aligned z hz) i

theorem qzero (p : Parent C U) (z : C) : qbit z.val = 0 ↔ wt z.val%4=0 := by
  unfold qbit; rw [ZMod.natCast_eq_zero_iff]; have := p.even z; omega

theorem physical_bounds (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (l : Module.Dual F U) (od : l (param ch.a 1)=1) (s : Sites) (hs : Finset.univ.map s=block l) :
    OrdinaryBounds s pos.e pos.f U := by
  constructor
  · intro z norm
    by_contra! bad
    obtain ⟨m,_,hm⟩ := coset_form p ch z.val
    exact (score_bound p ch pos.comp z bad.1 m hm l od s hs).2.1
      (ordinary_outer p ch pos.comp pos.e pos.eight z bad.1 bad.2) norm
  · intro z zd minor
    by_contra! bad
    have zn : z≠0 := by
      rintro rfl
      exact (by decide : ¬(ones (0:Word 5)=1 ∨ ones (0:Word 5)=4)) minor
    have four := ordinary_outer p ch pos.comp pos.e pos.eight z zn bad.1
    have q : qbit z.val.val=1 := (by decide : ∀ t : F, t≠0 → t=1) _ (fun h =>
      ((pos.zeroSet z zd).mp ((qzero p z.val).mp h)).elim zn bad.2)
    exact (score_bound p ch pos.comp z zn 0 (zero_phase p ch pos z zd) l od s hs).2.2 four rfl q minor

theorem distinct_phases (heavy : Heavy71) (p : Parent C U) (pos : Position C U) (ch : Chart C U)
    (l : Module.Dual F U) (od : l (param ch.a 1)=1) (s : Sites) (hs : Finset.univ.map s=block l) :
    Function.Injective (fun k : Fin 5 => atU (U:=pos.Q) (s k)) := by
  have atEq (k : Fin 5) : atU (U:=U) (s k)=l :=
    (Finset.mem_filter.mp (hs ▸ Finset.mem_map.mpr ⟨k,Finset.mem_univ k,rfl⟩ : s k ∈ block l)).2
  intro i j h
  by_contra ne
  have bad : column C (s i) = column C (s j) := by
    ext z
    have ex : z ∈ U ⊔ pos.Q := by rw [pos.comp.sup_eq_top]; trivial
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ex
    have a := DFunLike.congr_fun ((atEq i).trans (atEq j).symm) (⟨x,hx⟩ : U)
    have b := DFunLike.congr_fun h (⟨y,hy⟩ : pos.Q)
    change x.val (s i)+y.val (s i)=x.val (s j)+y.val (s j)
    exact congrArg₂ (·+·) a b
  have nz : column C (s i) ≠ 0 := by
    intro eq
    have one : (atU (U:=U) (s i)) (param ch.a 1)=1 := by rw [atEq,od]
    have zero := DFunLike.congr_fun eq (param ch.a 1).val
    exact (one_ne_zero : (1:F)≠0) (one.symm.trans zero)
  exact no_repeated_nonzero heavy C p.rank8 p.even p.distance (fun eq => ne (s.injective eq)) nz bad

end
end Binary73.Trunk51

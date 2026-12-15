import Binary73.Canonical51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

theorem dim_D (p : Parent C U) (hc : IsCompl U Q) :
    Module.finrank F Q = 4 ∧ Module.finrank F (D U Q)+Intrinsic.sIndex U=4 := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
  let L := Intrinsic.evalOn (Intrinsic.radical U)
  have hz (u : U) : L u.val = 0 := by
    apply LinearMap.ext; intro k
    have eq : Intrinsic.evalOn U k.val=0 := k.property.2
    exact (dot_comm _ _).trans (DFunLike.congr_fun eq u)
  have same : (L.comp Q.subtype).range=L.range := le_antisymm (LinearMap.range_comp_le_range _ _) (by
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ U ⊔ Q := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨v,hv⟩,?_⟩
    rw [map_add,hz ⟨u,hu⟩,zero_add]; rfl)
  have dr := LinearMap.finrank_range_add_finrank_ker (L.comp Q.subtype)
  rw [same] at dr
  have t := Submodule.finrank_add_eq_of_isCompl hc
  have dc : Module.finrank F C=8 := p.rank8
  have du := dim_four p
  change Module.finrank F Q=4 ∧ Module.finrank F (L.comp Q.subtype).ker + Module.finrank F L.range=4
  omega

def qZeros (U Q : Submodule F C) := Finset.univ.filter (fun z : Q => z ∈ D U Q ∧ qbit z.val.val=0)
def zCount (ch : Chart C U) (z : C) : ℤ :=
  ∑ i : Label, if qbit (z.val+(param ch.a i).val.val) = 0 then 1 else 0

theorem sum_cosets (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) :
    (∑ z : Q, zCount ch z.val) = (Intrinsic.delta C : ℤ) := by
  let v (x : C) : ℤ := if qbit x.val=0 then 1 else 0
  have count : (∑ x : C,v x)=(Intrinsic.delta C:ℤ) := by
    simp [v,qzero p,Intrinsic.delta,Finset.sum_boole]
  rw [←count]
  let e : Q × Label ≃ C := (Equiv.prodComm Q Label).trans (((param ch.a).prodCongr (Equiv.refl Q)).trans
    (U.prodEquivOfIsCompl Q hc).toEquiv)
  rw [←e.sum_comp v,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  change (if qbit (z.val.val+(param ch.a i).val.val)=0 then (1:ℤ) else 0) =
    if qbit ((param ch.a i).val.val+z.val.val)=0 then 1 else 0
  rw [add_comm]

theorem delta_formula (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (adapt : Aligned U Q) :
    (Intrinsic.delta C : ℤ) = 128 + 4*(Fintype.card (D U Q):ℤ) - 8*((qZeros U Q).card:ℤ) := by
  have single (z : Q) : zCount ch z.val =
      8+4*(if z ∈ D U Q then 1 else 0 : ℤ)-8*(if z ∈ D U Q ∧ qbit z.val.val=0 then 1 else 0 : ℤ) := by
    obtain ⟨m,hm,qm⟩ := coset_form p ch z.val
    have massEq : zCount ch z.val = totalA (qbit z.val.val) m := by
      unfold zCount totalA alpha
      simp_rw [qm]
    rw [massEq]
    by_cases zd : z ∈ D U Q
    · have zeroForm := adapt z zd
      have m0 : m=0 := (by decide : ∀ n : Label, (∀ i,bit n i=0) → n=0) m
        (fun i => (hm i).symm.trans (DFunLike.congr_fun zeroForm _))
      rw [m0]
      rcases (by decide : ∀ q : F, q=0 ∨ q=1) (qbit z.val.val) with h|h <;> simp [zd,h] <;> decide
    · have notK := mt (mask_D_iff p ch z m hm).mpr zd
      have h := (by decide +kernel : ∀ q : F, ∀ m : Label, (¬∀ i : Label,i.val<4 → bit m i=0) → totalA q m =8) (qbit z.val.val) m notK
      simp [zd,h]
  have nq : Fintype.card Q = 16 := by
    rw [Module.card_eq_pow_finrank (K:=F),(dim_D p hc).1]; decide
  have dcard : (Finset.univ.filter (fun z : Q => z ∈ D U Q)).card=Fintype.card (D U Q) :=
    (Fintype.card_subtype _).symm
  rw [←sum_cosets p ch hc]
  simp_rw [single]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nq,dcard,qZeros]
  norm_num

theorem zero_in (U Q : Submodule F C) : (0:Q) ∈ qZeros U Q := by
  simp [qZeros,qbit,wt]

theorem s_ne_two (p : Parent C U) : Intrinsic.sIndex U≠2 := by
  intro s
  obtain ⟨ch⟩ := chart_exists p
  obtain ⟨Q,hc,ha⟩ := aligned_exists p ch
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
  have d := (dim_D p hc).2
  have n : Fintype.card (D U Q)=4 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F (D U Q)=2 by omega]; decide
  have h := delta_formula p ch hc ha
  rw [p.delta144,n] at h
  have positive := Finset.card_pos.mpr ⟨0,zero_in U Q⟩
  omega

theorem distinguished_f (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (ha : Aligned U Q)
    (s : Intrinsic.sIndex U=1) :
    ∃ f : Q, f≠0 ∧ f ∈ D U Q ∧ ∀ z ∈ D U Q, wt z.val.val%4=0 ↔ z=0 ∨ z=f := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
  have d := (dim_D p hc).2
  have n : Fintype.card (D U Q)=8 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F (D U Q)=3 by omega]; decide
  have h := delta_formula p ch hc ha
  rw [p.delta144,n] at h
  have cnt : (qZeros U Q).card=2 := by omega
  have iz := zero_in U Q
  let Z := qZeros U Q
  have er : (Z.erase 0).card=1 := by rw [Finset.card_erase_of_mem iz,cnt]
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp er
  have inf : f ∈ Z.erase 0 := hf.symm ▸ Finset.mem_singleton_self f
  have fZ := Finset.mem_erase.mp inf
  refine ⟨f,fZ.1,(Finset.mem_filter.mp fZ.2).2.1,?_⟩
  intro z zd
  rw [←qzero p]
  constructor
  · intro hz
    by_cases eq : z=0
    · exact Or.inl eq
    · have inZ : z ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zd,hz⟩
      have h := Finset.mem_erase.mpr ⟨eq,inZ⟩
      rw [hf] at h; exact Or.inr (Finset.mem_singleton.mp h)
  · rintro (rfl|rfl)
    · simp [qbit,wt]
    · exact (Finset.mem_filter.mp fZ.2).2.2
end
end Binary73.Trunk51

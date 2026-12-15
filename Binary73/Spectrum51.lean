import Binary73.Parent51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

theorem card_four (p : Parent C U) : Fintype.card U = 16 := by
  rw [Module.card_eq_pow_finrank (K:=F),dim_four p]; decide

private theorem dual_char (l : Module.Dual F U) :
    (∑ u : U, sign (l u)) = if l=0 then (Fintype.card U:ℤ) else 0 := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup (↥U) := Submodule.addCommGroup (R:=F) (M:=C) U
  have hz : l.toAddMonoidHom = 0 ↔ l = 0 :=
    ⟨fun h => LinearMap.ext (fun u => DFunLike.congr_fun h u), fun h => by subst l; rfl⟩
  have h := char_sum (G:=↥U) l.toAddMonoidHom
  rw [if_congr hz rfl rfl] at h
  exact h

theorem dual_orth (l m : Module.Dual F U) :
    (∑ u : U, sign (l u)*sign (m u)) = if l=m then (Fintype.card U:ℤ) else 0 := by
  simp_rw [←sign_add]
  have hm : l+m=0 ↔ l=m := by
    constructor
    · intro h; ext u
      exact (by decide : ∀ x y : F, x+y=0 → x=y) _ _ (DFunLike.congr_fun h u)
    · rintro rfl; ext u; exact (by decide : ∀ x : F, x+x=0) _
  exact (dual_char (l+m)).trans (if_congr hm rfl rfl)

theorem physical_walsh (p : Parent C U) (z : C) (l : Module.Dual F U) :
    (∑ u : U, (73-2*(wt (z.val+u.val.val):ℤ))*sign (l u)) =
       16 * ∑ j ∈ block l, sign (z.val j) := by
  have one (u : U) : (73-2*(wt (z.val+u.val.val):ℤ))*sign (l u) =
      ∑ j, sign (z.val j)*(sign (atU (U:=U) j u)*sign (l u)) := by
    have hs : signed Finset.univ (z.val+u.val.val) = 73-2*(wt (z.val+u.val.val):ℤ) := signed_univ _
    rw [←hs]
    simp only [signed,Finset.sum_mul,Pi.add_apply,sign_add,mul_assoc]; rfl
  simp_rw [one]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum, dual_orth, card_four p]
  simp only [block, Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

structure Spectrum (C : BinaryCode 73) (U : Submodule F C) where
  v : U
  b : U
  c : U
  wv : wt v.val.val = 40
  wb : wt b.val.val = 36
  wc : wt c.val.val = 36
  bc : b ≠ c
  profile : ∀ u : U, (73-2*(wt u.val.val : ℤ)) =
    5 + (if u=0 then 68 else 0) - (if u=b then 4 else 0) -
    (if u=c then 4 else 0) - (if u=v then 12 else 0)

theorem spectrum_exists (p : Parent C U) : Nonempty (Spectrum C U) := by
  classical
  let S (n : Nat) := Finset.univ.filter (fun u : U => wt u.val.val = n)
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (S 40).card=1 from p.typeA.2.2)
  obtain ⟨b,c,bc,hbc⟩ := Finset.card_eq_two.mp (show (S 36).card=2 from p.typeA.2.1)
  have mem (u : U) (n) : u ∈ S n ↔ wt u.val.val=n := by simp [S]
  have wv : wt v.val.val=40 := (mem v 40).mp (by rw [hv]; simp)
  have wb : wt b.val.val=36 := (mem b 36).mp (by rw [hbc]; simp)
  have wc : wt c.val.val=36 := (mem c 36).mp (by rw [hbc]; simp)
  have w0 : wt (0:U).val.val=0 := by simp [wt]
  have vb : v ≠ b := fun h => by rw [h,wb] at wv; contradiction
  have vc : v ≠ c := fun h => by rw [h,wc] at wv; contradiction
  have vn : v ≠ 0 := fun h => by rw [h,w0] at wv; contradiction
  have bn : b ≠ 0 := fun h => by rw [h,w0] at wb; contradiction
  have cn : c ≠ 0 := fun h => by rw [h,w0] at wc; contradiction
  let small : Finset U := {v,b,c,0}
  have incl : S 34 ⊆ smallᶜ := by
    intro u hu
    have wu := (mem u 34).mp hu
    simp only [small,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl) <;> omega
  have equal : S 34 = smallᶜ := Finset.eq_of_subset_of_card_le incl (by
    rw [Finset.card_compl,card_four p,show (S 34).card=12 from p.typeA.1]
    simp [small,vb,vc,vn,bc,bn,cn])
  refine ⟨⟨v,b,c,wv,wb,wc,bc,?_⟩⟩
  intro u
  by_cases u0 : u=0
  · subst u; simp [Ne.symm bn,Ne.symm cn,Ne.symm vn]
  by_cases ub : u=b
  · subst u; simp [wb,bn,bc,Ne.symm vb]
  by_cases uc : u=c
  · subst u; simp [wc,cn,Ne.symm bc,Ne.symm vc]
  by_cases uv : u=v
  · subst u; simp [wv,vn,vb,vc]
  have wu : wt u.val.val=34 := (mem u 34).mp (by rw [equal]; simp [small,ub,uc,uv,u0])
  simp [wu,ub,uc,uv,u0]

theorem odd_block_data (p : Parent C U) (x : Spectrum C U) (l : Module.Dual F U)
    (hv : l x.v = 1) : (block l).card = 5 ∧ l x.b + l x.c = 1 := by
  have nz : l ≠ 0 := fun h => by rw [h] at hv; exact (zero_ne_one : (0:F) ≠ 1) hv
  have hh := physical_walsh p 0 l
  simp only [Submodule.coe_zero,zero_add, Pi.zero_apply,sign,ite_true,Finset.sum_const,
    nsmul_eq_mul,mul_one] at hh
  change (∑ u : U, (73 - 2 * (wt u.val.val:ℤ)) * sign (l u)) = 16 * ((block l).card:ℤ) at hh
  have ch := dual_char l
  rw [if_neg nz] at ch
  simp_rw [x.profile] at hh
  simp only [sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.mul_sum,ch,map_zero,hv] at hh
  have s0 : sign 0 = 1 := by decide
  have s1 : sign 1 = -1 := by decide
  have bit (a : F) : sign a=1 ∨ sign a= -1 := (by decide : ∀ t : F, sign t=1 ∨ sign t= -1) a
  have pair : sign (l x.b) + sign (l x.c) = 0 ∧ (block l).card = 5 := by
    rcases bit (l x.b) with hb|hb <;> rcases bit (l x.c) with hc|hc <;> omega
  exact ⟨pair.2, (by decide : ∀ a b : F, sign a + sign b = 0 → a+b=1) _ _ pair.1⟩

theorem odd_block_five (p : Parent C U) (x : Spectrum C U) (l : Module.Dual F U)
    (hv : l x.v = 1) : (block l).card = 5 := (odd_block_data p x l hv).1

theorem spectrum_plane (p : Parent C U) (x : Spectrum C U) : x.b + x.c = x.v := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup (↥U) := Submodule.addCommGroup (R:=F) (M:=C) U
  have vn : x.v ≠ 0 := by intro eq; have h := x.wv; rw [eq] at h; simpa [wt] using h
  obtain ⟨m,hm⟩ := Module.Projective.exists_dual_eq_one F vn
  have aux (l : Module.Dual F U) : l x.b + l x.c = l x.v := by
    rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) (l x.v) with h|h
    · have both := (odd_block_data p x (m+l) (by simp [hm,h])).2
      have a := (odd_block_data p x m hm).2
      simp only [LinearMap.add_apply] at both
      linear_combination both - a - h
    · exact ((odd_block_data p x l h).2).trans h.symm
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro l; rw [map_sub,map_add,aux,sub_self]

/-- Enumerate exactly the five physical coordinates in a block. -/
theorem sites_of_card {l : Module.Dual F U} (h : (block l).card=5) :
    ∃ s : Sites, Finset.univ.map s = block l := by
  let e := (block l).equivFinOfCardEq h
  let emb : Sites := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨emb,?_⟩
  ext j
  constructor
  · intro hj; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj; exact (e.symm i).property
  · intro hj; exact Finset.mem_map.mpr ⟨e ⟨j,hj⟩,Finset.mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨j,hj⟩)⟩

theorem five_sites (p : Parent C U) (x : Spectrum C U) (l : Module.Dual F U) (h : l x.v=1) :
    ∃ s : Sites, Finset.univ.map s = block l := sites_of_card (odd_block_five p x l h)

end
end Binary73.Trunk51

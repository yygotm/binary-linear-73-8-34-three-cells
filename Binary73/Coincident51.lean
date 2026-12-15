import Binary73.Outside51

namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

/-- The two distinguished directions coincide for this *particular* aligned complement. -/
structure Coincident (U Q : Submodule F C) (e : Q) : Prop where
  comp : IsCompl U Q
  aligned : Aligned U Q
  eight : outer U e.val=8
  ne_zero : e≠0
  mem : e∈D U Q
  zeros : ∀ z∈D U Q, wt z.val.val%4=0 ↔ z=0 ∨ z=e

/-- The unconditional alternative, relative to the Heavy71 hypothesis. -/
theorem parent_alternative (heavy : Heavy71) (p : Parent C U) :
    Intrinsic.sIndex U=1 ∧ ((∃ (Q : Submodule F C) (e : Q), Coincident U Q e) ∨
      ∃ (pos : Position C U) (k : Fin 9 × Fin 9), k∈allowed ∧
        AtLeaf pos k.1.val (8-k.1.val-k.2.val) k.2.val) := by
  refine ⟨parent_s_one p,?_⟩
  rcases parent_reduction heavy p with h|⟨s,Q,e,f,hc,al,he,fn,fd,hf,ex|⟨pos,k,_,_,_,hk,hL⟩⟩
  · exact False.elim (s_ne_zero p h)
  · have ew := (he e).mpr rfl
    rcases ex with out|eq
    · exact False.elim (out (outside_impossible heavy (cell_iff.mpr ⟨p,s⟩) hc al e f ew fn fd hf))
    · subst f; exact Or.inl ⟨Q,e,hc,al,ew,fn,fd,hf⟩
  · exact Or.inr ⟨pos,k,hk,hL⟩

/-- On a physical quintet, the distinguished direction on the exceptional
    branch is either a normal or has exactly one minority bit. -/
theorem coincident_quintet (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e)
    (ch : Chart C U) (l : Module.Dual F U) (oddness : l (param ch.a 1)=1)
    (s : Sites) (sites : Finset.univ.map s=block l) : normal s e ∨ minority s e := by
  classical
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
  by_cases hn : normal s e
  · exact Or.inl hn
  have p := (cell_iff.mp cell).1
  let L := (diff s Q).comp (D U Q).subtype
  have B (z : D U Q) (zn : z.val≠0) := score_bound p ch h.comp z.val zn 0
    (orthogonal_phase p ch z.val.val (h.aligned z.val z.property)) l oddness s sites
  have out (z : D U Q) (zn : z.val≠0) (ne : z.val≠e) :=
    ordinary_outer p ch h.comp e h.eight z.val zn ne
  have inj : Function.Injective L := by
    rw [←LinearMap.ker_eq_bot]
    apply bot_unique; intro z hz
    change z=0
    by_contra n
    have zn : z.val≠0 := fun eq => n (Subtype.ext eq)
    have norm := (diff_zero s z.val).mp hz
    exact (B z zn).2.1 (out z zn (fun eq => hn (eq ▸ norm))) norm
  have dim := (dim_D p h.comp).2
  have one := cell.sOne
  obtain ⟨z,hz⟩ := meets_standard L (by rw [LinearMap.finrank_range_of_inj inj]; omega)
  have m := (diff_minor s z.val).mp hz
  have zn : z.val≠0 := by intro eq; rw [eq] at m; exact (by decide : ¬(ones (0:Word 5)=1 ∨ ones (0:Word 5)=4)) m
  by_cases eq : z.val=e
  · exact Or.inr (eq ▸ m)
  · have q : qbit z.val.val.val=1 := (by decide : ∀ x : F,x≠0 → x=1) _ (fun qz =>
      ((h.zeros z.val z.property).mp ((qzero p z.val.val).mp qz)).elim zn eq)
    exact False.elim ((B z zn).2.2 (out z zn eq) rfl q m)



theorem coincident_row (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) (ch : Chart C U) :
    ∃ sites : Fin 8 → Sites, (∀ i, Finset.univ.map (sites i)=block (odd ch.a i)) ∧
      (∑ j, mult ch e.val j)=24 ∧
      (∑ x, (difference (mult ch e.val) x)^2)=
        36+8*((Finset.univ.filter (fun i => normal (sites i) e)).card:ℤ) := by
  have p := (cell_iff.mp cell).1
  obtain ⟨sites,bs⟩ := enumerate_odd p ch
  have q := (qzero p e.val).mpr ((h.zeros e h.mem).mpr (Or.inr rfl))
  have on (i : Fin 8) := row_equations p ch h.comp e h.ne_zero 0
    (orthogonal_phase p ch e.val (h.aligned e h.mem)) _ (oddLabel i)
    (odd_reads_label ch i) ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  have al (i : Fin 8) := alpha_zero (oddLabel i) ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  have tot := (on 0).1
  rw [q,h.eight,(al 0).1] at tot
  have mass24 : (∑ i,(mult ch e.val i:ℤ))=24 := by
    change (∑ i,mass ch e.val i)=24; omega
  refine ⟨sites,bs,by exact_mod_cast mass24,?_⟩
  let d := difference (mult ch e.val)
  have square (i : Fin 8) : (transform d i)^2=36+64*(if normal (sites i) e then 1 else 0 : ℤ) := by
    have H := (on i).2
    rw [q,(al i).2.2.1,block_sum_sites _ _ (bs i) e] at H
    have tf : transform d i = hat (mass ch e.val) (oddLabel i) := (odd_transform (mult ch e.val) i).symm
    rw [tf]
    have vals := five_scores (values (sites i) e)
    by_cases nn : normal (sites i) e
    · rw [if_pos nn]; rcases vals.2.1.mp nn with a|a <;> rw [a] at H <;> norm_num at H ⊢ <;> nlinarith
    · have mm := (coincident_quintet cell h ch _ (odd_one ch i) (sites i) (bs i)).resolve_left nn
      rw [if_neg nn]; rcases vals.2.2.mp mm with a|a <;> rw [a] at H <;> norm_num at H ⊢ <;> nlinarith
  have energy := parseval8 d
  simp_rw [square] at energy
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at energy
  change (∑ x,d x^2)=_
  omega

theorem leaf008_impossible (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ¬AtLeaf pos 0 0 8 := fun leaf => excludes_classified cell (leaf008_to_branch pos leaf)
end
end Binary73.Trunk51

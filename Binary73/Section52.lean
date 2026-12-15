import Binary73.Coset52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

def sectionH (U : Submodule F C) := (Intrinsic.evalOn (Intrinsic.radical U)).ker

theorem subU (U : Submodule F C) : U≤sectionH U := by
  intro u hu
  apply LinearMap.ext; intro k
  exact (dot_comm _ _).trans (DFunLike.congr_fun (show Intrinsic.evalOn U k.val=0 from k.property.2) (⟨u,hu⟩:U))

theorem section_size (cell : Intrinsic.Cell C U 34) : Fintype.card (sectionH U)=128 := by
  let L := Intrinsic.evalOn (Intrinsic.radical U)
  have d := LinearMap.finrank_range_add_finrank_ker L
  have dc : Module.finrank F C=8 := cell.rank8
  have r : Module.finrank F L.range=1 := cell.sOne
  rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F (sectionH U)=7 by change Module.finrank F L.ker=7; omega]; decide

theorem section_full (p : Parent C U) (h : Coincident U Q e) :
    ∀ j : Fin 73,atU (U:=sectionH U) j≠0 := by
  let S := (Intrinsic.support U)ᶜ
  have out : S.filter (fun j => e.val.val j≠0)=S := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by change (Intrinsic.support U)ᶜ.card ≤ outer U e.val; rw [support_size p,h.eight])
  intro j hz
  have zero (x : sectionH U) : x.val.val j=0 := DFunLike.congr_fun hz x
  have oj : j∈S := by
    simp only [S,Intrinsic.support,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_not]
    exact fun u => zero ⟨u.val,subU U u.property⟩
  have inS : j ∈ S.filter (fun j => e.val.val j≠0) := out.symm ▸ oj
  exact (Finset.mem_filter.mp inS).2 (zero ⟨e.val,h.mem⟩)

theorem e_orthogonal (p : Parent C U) (h : Coincident U Q e) (x : sectionH U) :
    dot x.val.val e.val.val=0 := by
  have q (z : Q) (zd : z∈D U Q) : qbit z.val.val=0 ↔ z=0 ∨ z=e :=
    (qzero p z.val).trans (h.zeros z zd)
  have qe := (q e h.mem).mpr (Or.inr rfl)
  have sep (z : Q) (zd : z∈D U Q) : dot z.val.val e.val.val=0 := by
    have pd := (D U Q).add_mem zd h.mem
    have h0 : (z+e=0 ∨ z+e=e) ↔ z=0 ∨ z=e := by
      have zz : z+e=0 ↔ z=e := ⟨fun t => Subtype.ext (Subtype.ext ((add_eq_zero_iff_eq _ _).mp
        (congrArg (fun w : Q => w.val.val) t))), fun t => by subst z; ext j; exact (by decide : ∀ a : F,a+a=0) _⟩
      have ee : z+e=e ↔ z=0 := ⟨fun t => add_right_cancel (t.trans (zero_add e).symm),fun t => by rw [t,zero_add]⟩
      rw [zz,ee,or_comm]
    have iff := (q _ pd).trans (h0.trans (q z zd).symm)
    have same := (by decide : ∀ a b : F,(a=0 ↔ b=0) → a=b) _ _ iff
    have plus := qbit_add p z.val e.val; rw [qe,add_zero] at plus
    have diff : qbit z.val.val=qbit z.val.val+dot z.val.val e.val.val := same.symm.trans plus
    exact (by decide : ∀ a b : F,a=a+b → b=0) _ _ diff
  have mem : x.val∈U⊔Q := by rw [h.comp.sup_eq_top]; trivial
  obtain ⟨u,hu,z,hz,uz⟩ := Submodule.mem_sup.mp mem
  have inH : u+z∈sectionH U := uz ▸ x.property
  have zH : z∈sectionH U := (sectionH U).add_mem_iff_right (subU U hu) |>.mp inH
  have u0 : dot u.val e.val.val=0 := (dot_comm _ _).trans (DFunLike.congr_fun (h.aligned e h.mem) (⟨u,hu⟩:U))
  rw [←uz]; change dot (u.val+z.val) e.val.val=0; rw [dot_add_left,u0,zero_add]
  exact sep (⟨z,hz⟩:Q) zH

theorem outside_exists (p : Parent C U) (h : Coincident U Q e) (so : Intrinsic.sIndex U=1) :
    ∃ y : Q,y∉D U Q := by
  by_contra! all
  have top : D U Q=⊤ := top_unique (fun x _ => all x)
  have d := dim_D p h.comp
  rw [top,finrank_top,so] at d; omega

-- Exactly two of the four low labels flip. The unique nonzero label of
-- the kernel is k0; the e-translate also has two flips with the same difference.
theorem flip_pattern (p : Parent C U) (ch : Chart C U) (h : Coincident U Q e) (y : Q) (yd : y∉D U Q) :
    ∃ k0 : Label,k0≠0 ∧ k0.val<4 ∧ ∀ i : Label,i.val<4 →
      (dot y.val.val (param ch.a i).val.val=1 ↔ i≠0 ∧ i≠k0) ∧
      dot y.val.val (e.val.val+(param ch.a (i^^^k0)).val.val)=dot y.val.val (e.val.val+(param ch.a i).val.val) := by
  obtain ⟨m,hm⟩ := form_label ch.a (Intrinsic.evalOn U y.val)
  have nd := mt (mask_D_iff p ch y m hm).mpr yd
  obtain ⟨k0,kn,kl,all⟩ := (by decide +kernel : ∀ m : Label,(¬∀ i : Label,i.val<4 → bit m i=0) →
    ∃ k0 : Label,k0≠0 ∧ k0.val<4 ∧ ∀ i : Label,i.val<4 →
      (bit m i=1 ↔ i≠0 ∧ i≠k0) ∧ bit m (i^^^k0)=bit m i) m nd
  refine ⟨k0,kn,kl,fun i hi => ?_⟩
  have val (j : Label) : dot y.val.val (param ch.a j).val.val=bit m j := hm j
  simp only [dot_add_right,val,(all i hi).2]
  exact ⟨(all i hi).1,trivial⟩
end
end Binary73.Coincident52

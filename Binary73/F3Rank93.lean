import Binary73.F4Support64

namespace Binary73.F3Rank93
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Rank62 F4Hits63
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

/- The private dimension calculation is reproduced here for
   arbitrary affine evaluation. rank_drop itself is called directly. -/
local instance : Finite (Module.Dual F (Word 4)) :=
  Finite.of_injective (fun l : Module.Dual F (Word 4) => (l : Word 4 → F)) DFunLike.coe_injective
local instance : Fintype Domain := Fintype.ofFinite _

private theorem domain_dim : Module.finrank F Domain = 5 := by
  simp [Domain,Word,F,Module.finrank_prod]

/-- Read the affine dimension in its geometric sense. A point is required so
    that the constant term of a vanishing affine functional is determined. -/
private theorem eval_rank {ι : Type*} [Fintype ι] (u : ι → Word 4) (base : ι)
    (A : Domain →ₗ[F] (ι → F)) (ev : ∀ a i, A a i = a.1 + a.2 (u i)) :
    Module.finrank F A.range = affDim u + 1 := by
  let W := vectorSpan F (Set.range u)
  have spanEq : W = Submodule.span F (Set.range fun i => u i - u base) :=
    vectorSpan_range_eq_span_range_vsub_right F u base
  have ann (l : Module.Dual F (Word 4)) :
      l ∈ W.dualAnnihilator ↔ ∀ i, l (u i) = l (u base) := by
    have criterion : W ≤ l.ker ↔ ∀ i, l (u i) = l (u base) := by
      rw [spanEq, Submodule.span_le]
      constructor
      · intro h i
        have hv : u i - u base ∈ l.ker := h ⟨i,rfl⟩
        simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero] using hv
      · rintro h _ ⟨i,rfl⟩
        change l (u i - u base) = 0
        rw [map_sub, h i, sub_self]
    constructor
    · intro h
      apply criterion.mp
      intro x hx
      exact (Submodule.mem_dualAnnihilator l).mp h x hx
    · intro h
      exact (Submodule.mem_dualAnnihilator l).mpr (fun x hx => criterion.mpr h hx)
  have vanish (a : Domain) : a ∈ A.ker ↔ ∀ i, a.1 + a.2 (u i) = 0 := by
    constructor
    · intro h i
      exact (ev a i).symm.trans (congrFun (LinearMap.mem_ker.mp h) i)
    · intro h
      exact LinearMap.mem_ker.mpr (funext fun i => (ev a i).trans (h i))
  let toAnn : A.ker →ₗ[F] W.dualAnnihilator := {
    toFun := fun a => ⟨a.val.2, (ann a.val.2).mpr (fun i =>
      add_left_cancel (((vanish a.val).mp a.property i).trans
        ((vanish a.val).mp a.property base).symm))⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective toAnn := by
    intro x y eq
    have eqLin : x.val.2 = y.val.2 := congrArg Subtype.val eq
    apply Subtype.ext
    refine Prod.ext ?_ eqLin
    have hx := (vanish x.val).mp x.property base
    have hy := (vanish y.val).mp y.property base
    rw [eqLin] at hx
    exact add_right_cancel (hx.trans hy.symm)
  have sur : Function.Surjective toAnn := by
    intro l
    let a : Domain := (-l.val (u base), l.val)
    have hz : a ∈ A.ker := (vanish a).mpr (fun i => by
      change -(l.val (u base)) + l.val (u i) = 0
      rw [(ann l.val).mp l.property i, neg_add_cancel])
    exact ⟨⟨a,hz⟩,rfl⟩
  have kerDim := (LinearEquiv.ofBijective toAnn ⟨inj,sur⟩).finrank_eq
  have dualDim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have rn := LinearMap.finrank_range_add_finrank_ker A
  have ambientDim : Module.finrank F (Word 4) = 4 := by simp [Word,F]
  rw [ambientDim] at dualDim
  rw [domain_dim] at rn
  change Module.finrank F A.range = Module.finrank F W + 1
  omega

private theorem hits_of_image (A : Domain →ₗ[F] Word 8) :
    hits A = 2^(Module.finrank F A.ker) * (isolated A).card := by
  unfold hits
  change (∑ i ∈ isolated A, (Finset.univ.filter fun x : Domain => A x = unitAt i).card) = _
  rw [Finset.sum_congr rfl (fun i hi => singleton_fiber A hi)]
  simp [Nat.mul_comm]

private theorem solve_three (a b : ℕ) (ha : a ≤ 4) (eq : 3 = 2^(4-a)*b) :
    a = 4 ∧ b = 3 := by
  interval_cases a <;> norm_num at * <;> omega

/-- The exponent and the number of isolated indices are attached to pts. -/
theorem hits_three_structure (pts : Fin 8 → Word 4) (h3 : hits (affineEval pts) = 3) :
    let r := affDim pts
    let j := (isolated (affineEval pts)).card
    3 = 2^(4-r)*j ∧ r = 4 ∧ j = 3 ∧ affDim (keptPoints pts) = 1 := by
  let A := affineEval pts
  let r := affDim pts
  let j := (isolated A).card
  have fullRank : Module.finrank F A.range = r + 1 := eval_rank pts 0 A (fun _ _ => rfl)
  have nr := LinearMap.finrank_range_add_finrank_ker A
  rw [domain_dim] at nr
  have small : r ≤ 4 := by omega
  have kerDim : Module.finrank F A.ker = 4-r := by omega
  have factor : 3 = 2^(4-r)*j := by
    calc
      3 = hits A := h3.symm
      _ = 2^(Module.finrank F A.ker)*j := hits_of_image A
      _ = _ := by rw [kerDim]
  obtain ⟨hr,hj⟩ := solve_three r j small factor
  obtain ⟨k,hk⟩ : ∃ k : Fin 8, k ∉ isolated A := by
    by_contra! all
    have allEight : (isolated A).card = 8 := by rw [Finset.eq_univ_of_forall all]; decide
    change j = 8 at allEight
    omega
  have restRank : Module.finrank F (remainingEval A).range = affDim (keptPoints pts) + 1 :=
    eval_rank (keptPoints pts) ⟨k,hk⟩ (remainingEval A) (fun _ _ => rfl)
  have drop : Module.finrank F (remainingEval A).range + j = Module.finrank F A.range := rank_drop A
  exact ⟨factor,hr,hj,by omega⟩

variable {C : BinaryCode 73} {U : Submodule F C}

/-- Preserve a bijection with all eight copies, as well as the spectrum. -/
private theorem enumerate_row (pos : Position C U) (ch : Chart C U)
    (total : (∑ i, mult ch pos.f.val i) = 8) :
    ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts := by
  let k := mult ch pos.f.val
  let V := Sigma (fun i : Label => Fin (k i))
  have card : Fintype.card V = 8 := by simpa [V, k] using total
  let e := (Fintype.equivFinOfCardEq card).symm
  let pts (t : Fin 8) := smallWord (e t).1
  refine ⟨pts, ⟨⟨e, fun _ => rfl⟩, ?_, ?_⟩⟩
  · intro i
    rw [Finset.card_filter]
    trans ∑ x : V, if smallWord x.1 = smallWord i then (1 : ℕ) else 0
    · exact e.sum_comp (fun x : V => if smallWord x.1 = smallWord i then (1 : ℕ) else 0)
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [k]
    · intro j _ hj
      have ne : smallWord j ≠ smallWord i := fun h => hj (Example50.enumSmall.injective h)
      simp [ne]
    · simp
  · intro m
    change signedPts pts m = hat (fun i => (k i : ℤ)) m
    unfold signedPts
    trans ∑ x : V, sign (lin m (smallWord x.1))
    · exact e.sum_comp (fun x : V => sign (lin m (smallWord x.1)))
    rw [Fintype.sum_sigma]
    simp [hat, lin_dot, bit]

/-- Use the given Family and its f direction all the way through the cut
    count. The tag count is the only numerical leaf hypothesis here. -/
theorem physical_hits_three {pos : Position C U} {ch : Chart C U} (p : Parent C U)
    (fam : Family pos ch) (three : tally fam.tag .F = 3) :
    ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 3 := by
  have out := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  have qf := (qzero p pos.f.val).mpr ((pos.zeroSet pos.f pos.fD).mpr (Or.inr rfl))
  obtain ⟨oddHat, total, _, _⟩ := ordinary_D_row p ch pos.comp pos.aligned pos.f pos.fn
    pos.fD out fam.sites fam.blocks
  obtain ⟨pts, row⟩ := enumerate_row pos ch (total qf)
  have coeff (i : Fin 8) : signedPts pts (oddLabel i) =
      -2 * ∑ j, sign (values (fam.sites i) pos.f j) :=
    (row.spectrum (oddLabel i)).trans (oddHat i)
  have values6 (i : Fin 8) : signedPts pts (oddLabel i) = 2 ∨
      signedPts pts (oddLabel i) = -2 ∨ isSix (signedPts pts (oddLabel i)) := by
    have h := (five_scores (values (fam.sites i) pos.f)).1
    have nn := (physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)).normals pos.f
    have notNormal : ¬normal (fam.sites i) pos.f := fun hn => (nn hn).elim pos.fn (Ne.symm pos.ne)
    have sc := (five_scores (values (fam.sites i) pos.f)).2.1.not.mp notNormal
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [coeff]
    unfold isSix
    omega
  have cut : tally fam.tag .F = hits (affineEval pts) := by
    rw [hits_odd_only pts values6, tally, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have mi := (five_scores (values (fam.sites i) pos.f)).2.2
    change minority (fam.sites i) pos.f ↔ _ at mi
    have tag : fam.tag i = .F ↔ isSix (signedPts pts (oddLabel i)) := by
      rw [← minority_tag pos ch fam i, mi, coeff]
      unfold isSix
      omega
    simp only [tag]
  exact ⟨pts, row, cut.symm.trans three⟩


#check hits_three_structure
#check physical_hits_three
#print axioms hits_three_structure
#print axioms physical_hits_three

end
end Binary73.F3Rank93

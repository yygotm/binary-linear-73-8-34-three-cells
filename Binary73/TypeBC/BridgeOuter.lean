import Binary73.TypeBC.Core










namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

variable {C : BinaryCode 73} {U : Submodule F C}


def bo (T : Finset (Fin 73)) (x : C) : Nat := (Tᶜ.filter fun j => x.val j ≠ 0).card

theorem supp_mono {W W' : Submodule F C} (h : W ≤ W') :
    Intrinsic.support W ⊆ Intrinsic.support W' := by
  intro j hj
  simp only [Intrinsic.support, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨⟨u, hu⟩, hne⟩ := hj
  exact ⟨⟨u, h hu⟩, hne⟩

theorem zero_off_supp {W : Submodule F C} {j : Fin 73} (hj : j ∉ Intrinsic.support W)
    (y : C) (hy : y ∈ W) : y.val j = 0 := by
  by_contra h
  apply hj
  simp only [Intrinsic.support, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨y, hy⟩, h⟩

theorem pair_count (T T' : Finset (Fin 73)) (hT : T ⊆ T') (a x : C)
    (ha1 : ∀ j ∈ T', j ∉ T → a.val j ≠ 0) (ha0 : ∀ j, j ∉ T' → a.val j = 0) :
    bo T x + bo T (x + a) = (T' \ T).card + 2 * bo T' x := by
  have split : ∀ y : C, bo T y = ((T' \ T).filter fun j => y.val j ≠ 0).card + bo T' y := by
    intro y
    unfold bo
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff]
      by_cases h1 : j ∈ T'
      · by_cases h2 : j ∈ T
        · simp [h1, h2]
        · simp [h1, h2]
      · have h2 : j ∉ T := fun h => h1 (hT h)
        simp [h1, h2]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_compl] at hj1 hj2
      exact hj2.1 hj1.1.1
  have same : bo T' (x + a) = bo T' x := by
    unfold bo
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : (x + a).val j = x.val j := by
        rw [Submodule.coe_add, Pi.add_apply, ha0 j h1, add_zero]
      rwa [this] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [Submodule.coe_add, Pi.add_apply, ha0 j h1, add_zero]
      exact h2
  have flip : ((T' \ T).filter fun j => (x + a).val j ≠ 0) =
      (T' \ T).filter (fun j => ¬ (x.val j ≠ 0)) := by
    apply Finset.filter_congr
    intro j hj
    rw [Finset.mem_sdiff] at hj
    have h := ha1 j hj.1 hj.2
    rw [Submodule.coe_add, Pi.add_apply]
    exact (by decide : ∀ s t : F, t ≠ 0 → (s + t ≠ 0 ↔ ¬ s ≠ 0)) _ _ h
  rw [split x, split (x + a), same, flip]
  have h := Finset.card_filter_add_card_filter_not (s := T' \ T) (fun j => x.val j ≠ 0)
  omega

theorem step (W W' : Submodule F C) (hle : W ≤ W') (hW'U : W' ≤ U)
    (hr : Module.finrank F W' = Module.finrank F W + 1) (d : Nat)
    (hd : ∀ x : C, x ∉ U → d ≤ bo (Intrinsic.support W) x) (x : C) (hx : x ∉ U) :
    2 * d ≤ (Intrinsic.support W' \ Intrinsic.support W).card + 2 * bo (Intrinsic.support W') x := by
  have hlt : W < W' := lt_of_le_of_ne hle (fun h => by subst h; omega)
  obtain ⟨a, haW', haW⟩ := SetLike.exists_of_lt hlt
  have ha0 : a ≠ 0 := fun h => haW (h ▸ W.zero_mem)
  have hdis : Disjoint W (Submodule.span F {a}) := (Submodule.disjoint_span_singleton' ha0).mpr haW
  have hsup : W ⊔ Submodule.span F {a} = W' := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr haW')
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {a})
      rw [disjoint_iff.mp hdis, finrank_bot, finrank_span_singleton ha0] at h1
      omega
  have ha1 : ∀ j ∈ Intrinsic.support W', j ∉ Intrinsic.support W → a.val j ≠ 0 := by
    intro j hj' hj ha
    simp only [Intrinsic.support, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    obtain ⟨⟨y, hy⟩, hne⟩ := hj'
    rw [← hsup, Submodule.mem_sup] at hy
    obtain ⟨w, hw, v, hv, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply hne
    change (w + c • a).val j = 0
    rw [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, ha,
      zero_off_supp hj w hw, smul_zero, add_zero]
  have ha0' : ∀ j, j ∉ Intrinsic.support W' → a.val j = 0 := fun j hj => zero_off_supp hj a haW'
  have pc := pair_count _ _ (supp_mono hle) a x ha1 ha0'
  have h1 := hd x hx
  have h2 := hd (x + a) (fun h => hx (by
    have := U.add_mem h (hW'U haW')
    rwa [add_assoc, show a + a = 0 by ext j; exact (by decide : ∀ t : F, t + t = 0) _,
      add_zero] at this))
  omega

theorem supp_bot : Intrinsic.support (⊥ : Submodule F C) = ∅ := by
  ext j
  simp only [Intrinsic.support, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_not]
  intro u
  have : u = 0 := Subsingleton.elim _ _
  rw [this]; rfl

theorem outer_ge3 (p : ParentCore C U) (x : C) (hx : x ∉ U) : 3 ≤ bo (Intrinsic.support U) x := by
  obtain ⟨V, mono, h3, hr, hs⟩ := p.flag
  subst h3
  have c0 : (Intrinsic.support (V 0)).card = 34 := by simpa using hs 0
  have c1 : (Intrinsic.support (V 1)).card = 51 := by simpa using hs 1
  have c2 : (Intrinsic.support (V 2)).card = 60 := by simpa using hs 2
  have c3 : (Intrinsic.support (V 3)).card = 65 := by simpa using hs 3
  have r0 : Module.finrank F (V 0) = 1 := hr 0
  have r1 : Module.finrank F (V 1) = 2 := hr 1
  have r2 : Module.finrank F (V 2) = 3 := hr 2
  have r3 : Module.finrank F (V 3) = 4 := hr 3
  have le01 : V 0 ≤ V 1 := mono (by decide)
  have le12 : V 1 ≤ V 2 := mono (by decide)
  have le23 : V 2 ≤ V 3 := mono (by decide)
  have sd (W W' : Submodule F C) (h : W ≤ W') :
      (Intrinsic.support W' \ Intrinsic.support W).card + (Intrinsic.support W).card =
        (Intrinsic.support W').card :=
    Finset.card_sdiff_add_card_eq_card (supp_mono h)
  have base : ∀ y : C, y ∉ V 3 → 34 ≤ bo (Intrinsic.support (⊥ : Submodule F C)) y := by
    intro y hy
    rw [supp_bot]
    have yn : y.val ≠ 0 := fun h => hy (by
      have : y = 0 := Subtype.ext h
      rw [this]; exact (V 3).zero_mem)
    have := p.distance y.val y.property yn
    unfold bo
    simpa [hammingNorm] using this
  have s0 := step ⊥ (V 0) bot_le (mono (by decide)) (by rw [r0, finrank_bot]) 34 base
  have b0 : ∀ y : C, y ∉ V 3 → 17 ≤ bo (Intrinsic.support (V 0)) y := by
    intro y hy
    have h := s0 y hy
    have h' := sd ⊥ (V 0) bot_le
    rw [supp_bot] at h h'
    rw [Finset.card_empty] at h'
    omega
  have s1 := step (V 0) (V 1) le01 (mono (by decide)) (by rw [r0, r1]) 17 b0
  have b1 : ∀ y : C, y ∉ V 3 → 9 ≤ bo (Intrinsic.support (V 1)) y := by
    intro y hy
    have h := s1 y hy
    have h' := sd _ _ le01
    omega
  have s2 := step (V 1) (V 2) le12 (mono (by decide)) (by rw [r1, r2]) 9 b1
  have b2 : ∀ y : C, y ∉ V 3 → 5 ≤ bo (Intrinsic.support (V 2)) y := by
    intro y hy
    have h := s2 y hy
    have h' := sd _ _ le12
    omega
  have s3 := step (V 2) (V 3) le23 le_rfl (by rw [r2, r3]) 5 b2
  have h := s3 x hx
  have h' := sd _ _ le23
  omega

theorem outer_ge4 (p : ParentCore C U) (x : C) (hx : x ∉ U) : 4 ≤ bo (Intrinsic.support U) x := by
  have h1 := outer_ge3 p x hx
  have h2 := p.outside x
  unfold bo at *
  omega

end
end Binary73.TypeBC.Bridge

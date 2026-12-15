import Binary73.Heavy71C.Enc4








namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators

theorem one_add_one_F : (1 : F) + 1 = 0 := by decide

theorem cntv_image {k : ℕ} (S : Finset (Word k)) (g : Word k ≃ₗ[F] Word k) (y : Word k) (v : F) :
    cntv (S.image g) y v = cntv S (adj g.toLinearMap y) v := by
  unfold cntv
  rw [Finset.filter_image, Finset.card_image_of_injective _ g.injective]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  rw [← dot_adj]
  rfl

theorem cntv_shift (S : Finset (Word 4)) (t y : Word 4) (v : F) :
    cntv (shiftS S t) y v = cntv S y (v + dot y t) := by
  unfold cntv shiftS
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
  congr 1
  ext s
  simp only [Finset.mem_filter]
  rw [dot_add_right]
  have e : dot y s + dot y t + v = dot y s + (v + dot y t) := by ring
  rw [e]


def Wf (B00 A B C : Finset (Word 4)) (α β : F) (y : Word 4) : ℕ :=
  cnt1 B00 y + cntv C y β + cntv B y α + cntv A y (α + β)


def PW (B00 A B C : Finset (Word 4)) : Prop :=
  ∀ (α β : F) (y : Word 4), ¬ (α = 0 ∧ β = 0 ∧ y = 0) → 18 ≤ Wf B00 A B C α β y

theorem dot_zero_left {k : ℕ} (t : Word k) : dot (0 : Word k) t = 0 := by simp [dot]

theorem Wf_shift (B00 A B C : Finset (Word 4)) (tB tC : Word 4) (α β : F) (y : Word 4) :
    Wf B00 (shiftS A (tB + tC)) (shiftS B tB) (shiftS C tC) α β y =
      Wf B00 A B C (α + dot y tB) (β + dot y tC) y := by
  unfold Wf
  rw [cntv_shift, cntv_shift, cntv_shift, dot_add_right]
  have e : α + β + (dot y tB + dot y tC) = α + dot y tB + (β + dot y tC) := by ring
  rw [e]

theorem PW_shift {B00 A B C : Finset (Word 4)} (hP : PW B00 A B C) (tB tC : Word 4) :
    PW B00 (shiftS A (tB + tC)) (shiftS B tB) (shiftS C tC) := by
  intro α β y hne
  rw [Wf_shift]
  apply hP
  rintro ⟨h1, h2, h3⟩
  apply hne
  subst h3
  rw [dot_zero_left, add_zero] at h1 h2
  exact ⟨h1, h2, rfl⟩

theorem Wf_image (B00 A B C : Finset (Word 4)) (g : Word 4 ≃ₗ[F] Word 4) (α β : F) (y : Word 4) :
    Wf (B00.image g) (A.image g) (B.image g) (C.image g) α β y =
      Wf B00 A B C α β (adj g.toLinearMap y) := by
  unfold Wf
  rw [cntv_image, cntv_image, cntv_image, ← cntv_zero, cntv_image, cntv_zero]

theorem PW_image {B00 A B C : Finset (Word 4)} (hP : PW B00 A B C) (g : Word 4 ≃ₗ[F] Word 4) :
    PW (B00.image g) (A.image g) (B.image g) (C.image g) := by
  intro α β y hne
  rw [Wf_image]
  apply hP
  rintro ⟨h1, h2, h3⟩
  apply hne
  refine ⟨h1, h2, ?_⟩
  by_contra hy
  exact adj_ne_zero g hy h3


theorem four_ineq {B00 A B C : Finset (Word 4)} (hA : A.card = 9) (hB : B.card = 9)
    (hC : C.card = 9) (hP : PW B00 A B C) (y : Word 4) (hy : y ≠ 0) :
    cnt1 A y ≤ 9 ∧ cnt1 B y ≤ 9 ∧ cnt1 C y ≤ 9 ∧
    18 ≤ cnt1 B00 y + cnt1 C y + cnt1 B y + cnt1 A y ∧
    18 + cnt1 C y + cnt1 A y ≤ cnt1 B00 y + 9 + cnt1 B y + 9 ∧
    18 + cnt1 B y + cnt1 A y ≤ cnt1 B00 y + cnt1 C y + 9 + 9 ∧
    18 + cnt1 C y + cnt1 B y ≤ cnt1 B00 y + 9 + 9 + cnt1 A y := by
  have h00 := hP 0 0 y (fun h => hy h.2.2)
  have h01 := hP 0 1 y (fun h => hy h.2.2)
  have h10 := hP 1 0 y (fun h => hy h.2.2)
  have h11 := hP 1 1 y (fun h => hy h.2.2)
  have eA := cntv_one A y
  have eB := cntv_one B y
  have eC := cntv_one C y
  simp only [Wf, add_zero, zero_add, one_add_one_F, cntv_zero] at h00 h01 h10 h11
  omega

theorem cube4_zero : cube4 0 = 0 := by
  funext i; simp [cube4, bits]

theorem cube4_ne_zero {y : Fin 16} (hy : y ≠ 0) : cube4 y ≠ 0 := by
  intro h
  exact hy (cube4_inj y 0 (h.trans cube4_zero.symm))

theorem singleB_of (S : Finset (Word 4))
    (h : ∀ y : Fin 16, y ≠ 0 →
      cnt1 S (cube4 y) ≤ r y.val ∧ 9 ≤ r y.val + cnt1 S (cube4 y)) :
    singleB (maskOf S) = true := by
  unfold singleB
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.mp hi
  have hne : (⟨i + 1, by omega⟩ : Fin 16) ≠ 0 := by
    intro h0
    have := congrArg Fin.val h0
    simp at this
  have := h ⟨i + 1, by omega⟩ hne
  rw [← ones_maskOf] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact this

theorem exists_tau (S : Finset (Word 4)) (hS : S.card = 9) (hs : singleB (maskOf S) = true) :
    ∃ τ : Fin 16, ∀ y ∈ r5, onesSh (maskOf S) τ.val y = 5 := by
  have h := chkTau_all (maskOf S) (maskOf_lt S)
  unfold chkTau at h
  rw [cnt_maskOf, hS, hs] at h
  simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨τ, hτ, hok⟩ := h
  refine ⟨⟨τ, hτ⟩, ?_⟩
  unfold tauOK at hok
  rw [List.all_eq_true] at hok
  intro y hy
  exact beq_iff_eq.mp (hok y hy)

theorem r5_lt : ∀ y ∈ r5, y < 16 := by decide

theorem r5_r : ∀ y ∈ r5, r y = 5 := by decide +kernel

theorem r5_ne : ∀ y ∈ r5, y ≠ 0 := by decide

theorem sigmaB_of (S : Finset (Word 4)) (h : ∀ y ∈ r5, ones (maskOf S) y = 5) :
    sigmaB (maskOf S) = true := by
  unfold sigmaB
  rw [List.all_eq_true]
  intro y hy
  exact beq_iff_eq.mpr (h y hy)

theorem inLstar (S : Finset (Word 4)) (hS : S.card = 9) (hs : singleB (maskOf S) = true)
    (hg : sigmaB (maskOf S) = true) : maskOf S ∈ LstarM := by
  have h := chk_all (maskOf S) (maskOf_lt S)
  unfold chk at h
  rw [cnt_maskOf, hS, hs, hg] at h
  simpa using h


def toF (b : Bool) : F := if b then 1 else 0

theorem wform_eq {B00 A B C : Finset (Word 4)} (hA : A.card = 9) (hB : B.card = 9)
    (hC : C.card = 9) (hR : ∀ y : Fin 16, cnt1 B00 (cube4 y) = r y.val)
    (al be : Bool) (y : Fin 16) :
    wform al be (maskOf A) (maskOf B) (maskOf C) y.val =
      Wf B00 A B C (toF al) (toF be) (cube4 y) := by
  unfold wform Wf
  rw [ones_maskOf, ones_maskOf, ones_maskOf, hR y]
  have eA := cntv_one A (cube4 y)
  have eB := cntv_one B (cube4 y)
  have eC := cntv_one C (cube4 y)
  cases al <;> cases be <;>
    simp only [fl, toF, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, if_true,
      if_false, Bool.false_eq_true, add_zero, zero_add, one_add_one_F, cntv_zero] <;> omega


theorem blocks32R {B00 A B C : Finset (Word 4)} (hA : A.card = 9) (hB : B.card = 9)
    (hC : C.card = 9) (hR : ∀ y : Fin 16, cnt1 B00 (cube4 y) = r y.val)
    (hP : PW B00 A B C) : ∃ α β y, Wf B00 A B C α β y = 32 := by

  have single : ∀ {A B C : Finset (Word 4)}, A.card = 9 → B.card = 9 → C.card = 9 →
      PW B00 A B C → singleB (maskOf A) = true ∧ singleB (maskOf B) = true ∧
        singleB (maskOf C) = true := by
    intro A B C hA hB hC hP
    have h4 := fun (y : Fin 16) (hy : y ≠ 0) =>
      four_ineq hA hB hC hP (cube4 y) (cube4_ne_zero hy)
    refine ⟨singleB_of A ?_, singleB_of B ?_, singleB_of C ?_⟩ <;>
    · intro y hy
      have := h4 y hy
      have := hR y
      omega
  obtain ⟨-, sB, sC⟩ := single hA hB hC hP
  obtain ⟨τB, hτB⟩ := exists_tau B hB sB
  obtain ⟨τC, hτC⟩ := exists_tau C hC sC

  let A' := shiftS A (cube4 τB + cube4 τC)
  let B' := shiftS B (cube4 τB)
  let C' := shiftS C (cube4 τC)
  have hA' : A'.card = 9 := (card_shiftS _ _).trans hA
  have hB' : B'.card = 9 := (card_shiftS _ _).trans hB
  have hC' : C'.card = 9 := (card_shiftS _ _).trans hC
  have hP' : PW B00 A' B' C' := PW_shift hP _ _
  obtain ⟨sA', sB', sC'⟩ := single hA' hB' hC' hP'
  have oB : ∀ y ∈ r5, ones (maskOf B') y = 5 := by
    intro y hy
    have h := onesSh_maskOf B τB ⟨y, r5_lt y hy⟩
    have h2 := ones_maskOf B' ⟨y, r5_lt y hy⟩
    change ones (maskOf B') y = _ at h2
    rw [h2, ← h]
    exact hτB y hy
  have oC : ∀ y ∈ r5, ones (maskOf C') y = 5 := by
    intro y hy
    have h := onesSh_maskOf C τC ⟨y, r5_lt y hy⟩
    have h2 := ones_maskOf C' ⟨y, r5_lt y hy⟩
    change ones (maskOf C') y = _ at h2
    rw [h2, ← h]
    exact hτC y hy
  have oA : ∀ y ∈ r5, ones (maskOf A') y = 5 := by
    intro y hy
    have hne : (⟨y, r5_lt y hy⟩ : Fin 16) ≠ 0 := by
      intro h0
      exact r5_ne y hy (congrArg Fin.val h0)
    have h4 := four_ineq hA' hB' hC' hP' (cube4 ⟨y, r5_lt y hy⟩) (cube4_ne_zero hne)
    have hr := hR ⟨y, r5_lt y hy⟩
    have h5 : r y = 5 := r5_r y hy
    have b5 := oB y hy
    have c5 := oC y hy
    have eA := ones_maskOf A' ⟨y, r5_lt y hy⟩
    have eB := ones_maskOf B' ⟨y, r5_lt y hy⟩
    have eC := ones_maskOf C' ⟨y, r5_lt y hy⟩
    change ones (maskOf A') y = _ at eA
    change ones (maskOf B') y = _ at eB
    change ones (maskOf C') y = _ at eC
    change cnt1 B00 _ = r y at hr
    omega
  have mA := inLstar A' hA' sA' (sigmaB_of A' oA)
  have mB := inLstar B' hB' sB' (sigmaB_of B' oB)
  have mC := inLstar C' hC' sC' (sigmaB_of C' oC)
  have ht := tri_all
  rw [List.all_eq_true] at ht
  have ht1 := ht _ mA
  unfold tri at ht1
  rw [List.all_eq_true] at ht1
  have ht2 := ht1 _ mB
  rw [List.all_eq_true] at ht2
  have ht3 := ht2 _ mC
  have hall : allGE (maskOf A') (maskOf B') (maskOf C') = true := by
    unfold allGE
    rw [List.all_eq_true]
    intro y hy
    have hy' := List.mem_range.mp hy
    rw [List.all_eq_true]
    intro p _
    rw [Bool.or_eq_true, decide_eq_true_eq]
    by_cases h0 : y = 0 ∧ p.1 = false ∧ p.2 = false
    · left
      obtain ⟨h1, h2, h3⟩ := h0
      simp [h1, h2, h3]
    · right
      have e := wform_eq hA' hB' hC' hR p.1 p.2 ⟨y, hy'⟩
      change wform p.1 p.2 (maskOf A') (maskOf B') (maskOf C') y = _ at e
      rw [e]
      apply hP'
      rintro ⟨h1, h2, h3⟩
      apply h0
      refine ⟨?_, ?_, ?_⟩
      · by_contra hne
        have hne' : (⟨y, hy'⟩ : Fin 16) ≠ 0 := fun h => hne (congrArg Fin.val h)
        exact cube4_ne_zero hne' h3
      · cases hp : p.1
        · rfl
        · rw [hp] at h1; exact absurd h1 (by decide)
      · cases hp : p.2
        · rfl
        · rw [hp] at h2; exact absurd h2 (by decide)
  rw [hall] at ht3
  simp only [Bool.not_true, Bool.false_or] at ht3
  unfold has32 at ht3
  rw [List.any_eq_true] at ht3
  obtain ⟨y, hy, hp⟩ := ht3
  have hy' := List.mem_range.mp hy
  rw [List.any_eq_true] at hp
  obtain ⟨p, _, h32⟩ := hp
  have e := wform_eq hA' hB' hC' hR p.1 p.2 ⟨y, hy'⟩
  change wform p.1 p.2 (maskOf A') (maskOf B') (maskOf C') y = _ at e
  rw [beq_iff_eq, e] at h32
  change Wf B00 (shiftS A (cube4 τB + cube4 τC)) (shiftS B (cube4 τB)) (shiftS C (cube4 τC))
    _ _ _ = 32 at h32
  rw [Wf_shift] at h32
  exact ⟨_, _, _, h32⟩

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.blocks32R

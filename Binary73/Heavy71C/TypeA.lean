import Binary73.Heavy71C.Gen
import Binary73.Heavy71C.CompA








namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators

set_option maxRecDepth 100000


def CoreA (Lf A B : Finset (Word 5)) : Prop :=
  A.card + B.card = 34 ∧ A.card % 2 = 0 ∧ A.card ≤ 28 ∧ B.card ≤ 28 ∧
  ∀ z, z ≠ 0 →
    18 ≤ cnt1 Lf z + cnt1 A z + cnt1 B z ∧ cnt1 A z + cnt1 B z ≤ 16 + cnt1 Lf z ∧
    18 + cnt1 B z ≤ cnt1 Lf z + cnt1 A z + B.card ∧
    cnt1 A z + B.card ≤ 16 + cnt1 Lf z + cnt1 B z

theorem CoreA_image {Lf A B : Finset (Word 5)} (h : CoreA Lf A B) (g : Word 5 ≃ₗ[F] Word 5) :
    CoreA (Lf.image g) (A.image g) (B.image g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have ci : ∀ S : Finset (Word 5), (S.image g).card = S.card :=
    fun S => Finset.card_image_of_injective _ g.injective
  refine ⟨by rw [ci, ci]; exact h1, by rw [ci]; exact h2, by rw [ci]; exact h3,
    by rw [ci]; exact h4, ?_⟩
  intro z hz
  rw [cnt1_image, cnt1_image, cnt1_image, ci]
  exact h5 _ (adj_ne_zero g hz)


theorem cnt1_blk (S : Finset (Word 5)) (al : Bool) (w : Fin 16) :
    cnt1 S (Fin.cons (toF al) (cube4 w) : Word 5) =
      cA (maskOf (sl S 0)) (maskOf (sl S 1)) al w.val := by
  unfold cA
  rw [cnt1_split, ones_maskOf, ones_maskOf, cnt_maskOf]
  have h1 := cntv_one (sl S 1) (cube4 w)
  cases al
  · simp only [toF, fl, Bool.false_eq_true, if_false, cntv_zero]
  · simp only [toF, fl, if_true]
    omega

theorem rA : ∀ (al : Bool) (w : Fin 16),
    (Finset.univ.filter (fun i : Fin 5 => (Fin.cons (toF al) (cube4 w) : Word 5) i = 1)).card =
      cA 278 1 al w.val := by decide +kernel

theorem cnt1_Estd_blk (al : Bool) (w : Fin 16) :
    cnt1 Estd (Fin.cons (toF al) (cube4 w) : Word 5) = cA 278 1 al w.val := by
  rw [cnt1_Estd]; exact rA al w

theorem rr : ∀ w : Fin 16, cA 278 1 false w.val = ones 278 w.val ∧
    cA 278 1 true w.val = ones 278 w.val + 1 := by decide +kernel

theorem charsA_wf : charsA.all (fun c => decide (c.2.1 < 16) && (c.1 || c.2.1 != 0)) = true := by
  decide +kernel

theorem toF_true : toF true = 1 := rfl
theorem toF_false : toF false = 0 := rfl

theorem cons_ne_zero5 (al : Bool) (w : Fin 16) (h : al = true ∨ w ≠ 0) :
    (Fin.cons (toF al) (cube4 w) : Word 5) ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := cons_eq_zero h0
  rcases h with rfl | hw
  · exact absurd h1 (by decide)
  · exact cube4_ne_zero hw h2


theorem smallA (S : Finset (Word 5)) (hc : S.card = 4 ∨ S.card = 8)
    (hW : ∀ z, z ≠ 0 → S.card + 2 ≤ 2 * cnt1 S z + 2 * cnt1 Estd z ∧
      2 * cnt1 S z + 2 ≤ S.card + 2 * cnt1 Estd z) : False := by
  have hn := card_sl_add S

  have hb : (sl S 0).card = (sl S 1).card := by
    have h := hW (Fin.cons (toF true) (cube4 0)) (cons_ne_zero5 true 0 (Or.inl rfl))
    have e1 := cnt1_split S (toF true) (cube4 0)
    have e2 := cntv_one (sl S 1) (cube4 0)
    have e3 := cnt1_Estd_blk true 0
    have e4 : cA 278 1 true (0 : Fin 16).val = 1 := by decide +kernel
    rw [cube4_zero] at e1 e2
    rw [cnt1_zero] at e1 e2
    rw [cube4_zero] at h e3
    rw [toF_true] at h e1 e3
    omega

  have facts : ∀ w : Fin 16, w ≠ 0 →
      (sl S 0).card + 1 ≤ 2 * ones (maskOf (sl S 0)) w.val + 2 * ones 278 w.val ∧
      2 * ones (maskOf (sl S 0)) w.val + 1 ≤ (sl S 0).card + 2 * ones 278 w.val ∧
      (sl S 1).card + 1 ≤ 2 * ones (maskOf (sl S 1)) w.val + 2 * ones 278 w.val ∧
      2 * ones (maskOf (sl S 1)) w.val + 1 ≤ (sl S 1).card + 2 * ones 278 w.val := by
    intro w hw
    have hF := hW (Fin.cons (toF false) (cube4 w)) (cons_ne_zero5 false w (Or.inr hw))
    have hT := hW (Fin.cons (toF true) (cube4 w)) (cons_ne_zero5 true w (Or.inr hw))
    have eF := cnt1_split S (toF false) (cube4 w)
    have eT := cnt1_split S (toF true) (cube4 w)
    have rF := cnt1_Estd_blk false w
    have rT := cnt1_Estd_blk true w
    have e2 := cntv_one (sl S 1) (cube4 w)
    have hr := rr w
    rw [toF_false, cntv_zero] at eF
    rw [toF_true] at eT
    rw [ones_maskOf, ones_maskOf]
    rw [toF_false] at hF rF
    rw [toF_true] at hT rT
    omega
  have sing : ∀ T : Finset (Word 4),
      (∀ w : Fin 16, w ≠ 0 → T.card + 1 ≤ 2 * ones (maskOf T) w.val + 2 * ones 278 w.val ∧
        2 * ones (maskOf T) w.val + 1 ≤ T.card + 2 * ones 278 w.val) →
      singA (maskOf T) = true := by
    intro T hT
    unfold singA
    rw [List.all_eq_true]
    intro i hi
    have hi' := List.mem_range.mp hi
    have hne : (⟨i + 1, by omega⟩ : Fin 16) ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      simp at this
    have := hT ⟨i + 1, by omega⟩ hne
    rw [cnt_maskOf]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact this
  have inL2 : ∀ T : Finset (Word 4), singA (maskOf T) = true → (T.card = 2 ∨ T.card = 4) →
      maskOf T ∈ L2 ∧ T.card = 2 := by
    intro T hs hcT
    have h := chkA_all (maskOf T) (maskOf_lt T)
    unfold chkA at h
    rw [hs, cnt_maskOf] at h
    have hm : maskOf T ∈ L2 := by
      rcases hcT with h2 | h4
      · rw [h2] at h; simpa using h
      · rw [h4] at h; simpa using h
    have hcn := L2_cnt
    rw [List.all_eq_true] at hcn
    have := hcn _ hm
    rw [cnt_maskOf] at this
    exact ⟨hm, by simpa using this⟩
  have s0 := sing (sl S 0) (fun w hw => ⟨(facts w hw).1, (facts w hw).2.1⟩)
  have s1 := sing (sl S 1) (fun w hw => ⟨(facts w hw).2.2.1, (facts w hw).2.2.2⟩)
  obtain ⟨m0, c0⟩ := inL2 (sl S 0) s0 (by omega)
  obtain ⟨m1, c1⟩ := inL2 (sl S 1) s1 (by omega)
  have hS4 : S.card = 4 := by omega

  have hp : pairA (maskOf (sl S 0)) 2 (maskOf (sl S 1)) 2 = true := by
    unfold pairA
    rw [List.all_eq_true]
    intro c hc
    have hwf := charsA_wf
    rw [List.all_eq_true] at hwf
    have h1 := hwf c hc
    have hok := charsA_ok
    rw [List.all_eq_true] at hok
    have h2 := beq_iff_eq.mp (hok c hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at h1
    obtain ⟨hlt, hnz⟩ := h1
    have hnz' : c.1 = true ∨ (⟨c.2.1, hlt⟩ : Fin 16) ≠ 0 := by
      rcases hnz with h | h
      · exact Or.inl h
      · exact Or.inr (fun h0 => h (congrArg Fin.val h0))
    have h := hW _ (cons_ne_zero5 c.1 ⟨c.2.1, hlt⟩ hnz')
    rw [cnt1_blk, cnt1_Estd_blk] at h
    change _ + 2 ≤ 2 * cA _ _ c.1 c.2.1 + 2 * cA 278 1 c.1 c.2.1 ∧
      2 * cA _ _ c.1 c.2.1 + 2 ≤ _ + 2 * cA 278 1 c.1 c.2.1 at h
    rw [h2, hS4] at h
    unfold cA at h
    rw [cnt_maskOf, c1] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hnone := pairA_none
  rw [List.all_eq_true] at hnone
  have h1 := hnone _ m0
  rw [List.all_eq_true] at h1
  have h2 := h1 _ m1
  rw [hp] at h2
  exact absurd h2 (by decide)


def cube5 (j : Fin 32) : Word 5 := bits j.val

theorem cube5_inj : ∀ a b : Fin 32, cube5 a = cube5 b → a = b := by decide +kernel

theorem cube5_bij : Function.Bijective cube5 :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun a b h => cube5_inj a b h, by simp [Word, ZMod.card]⟩

noncomputable def cubeE5 : Fin 32 ≃ Word 5 := Equiv.ofBijective cube5 cube5_bij

theorem cubeE5_apply (j : Fin 32) : cubeE5 j = cube5 j := rfl


def Bf (z : Word 5) : ℕ :=
  if z = 0 then 0 else 4 * ((Finset.univ.filter (fun i : Fin 5 => z i = 1)).card - 1) ^ 2

theorem sumB_fin : ∑ j : Fin 32, Bf (cube5 j) = 444 := by decide +kernel

theorem sumB : ∑ z : Word 5, Bf z = 444 := by
  rw [← Equiv.sum_comp cubeE5]
  simp only [cubeE5_apply]
  exact sumB_fin


def ind {k : ℕ} (A : Finset (Word k)) (x : Word k) : ℤ := if x ∈ A then 1 else 0

theorem walsh_ind {k : ℕ} (A : Finset (Word k)) (z : Word k) :
    walsh (ind A) z = (A.card : ℤ) - 2 * (cnt1 A z : ℤ) := by
  unfold walsh ind
  have e1 : ∑ x : Word k, (if x ∈ A then (1 : ℤ) else 0) * sign (dot z x) =
      ∑ x ∈ A, sign (dot z x) := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp
  rw [e1]
  have e2 : ∑ x ∈ A, sign (dot z x) =
      ∑ x ∈ A, ((1 : ℤ) - 2 * (if dot z x = 1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro x _
    rcases F_cases (dot z x) with h | h <;> simp [h, sign]
  rw [e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold cnt1
  rw [Finset.card_filter]
  simp

theorem parseval_set {k : ℕ} (A : Finset (Word k)) :
    ∑ z : Word k, ((A.card : ℤ) - 2 * (cnt1 A z : ℤ)) ^ 2 = 2 ^ k * (A.card : ℤ) := by
  have h := parseval (ind A)
  simp only [walsh_ind] at h
  rw [h]
  congr 1
  unfold ind
  have e : ∀ x : Word k, (if x ∈ A then (1 : ℤ) else 0) ^ 2 = if x ∈ A then 1 else 0 := by
    intro x; split_ifs <;> simp
  simp only [e]
  rw [← Finset.sum_filter]
  simp

theorem cnt1_compl5 (S : Finset (Word 5)) (z : Word 5) (hz : z ≠ 0) :
    cnt1 Sᶜ z + cnt1 S z = 16 := by
  have h := cnt1_univ5 z hz
  unfold cnt1 at h ⊢
  rw [Finset.card_filter, Finset.card_filter] at *
  exact (Finset.sum_compl_add_sum S _).trans h

theorem card_compl5 (S : Finset (Word 5)) : Sᶜ.card + S.card = 32 := by
  have h := Finset.card_add_card_compl S
  have e : Fintype.card (Word 5) = 32 := by
    rw [← Finset.card_univ, card_univ_word]; norm_num
  omega

theorem sizesA : ∀ a : Fin 35, a.val % 2 = 0 → a.val ≤ 28 → 34 - a.val ≤ 28 →
    644 ≤ a.val * a.val + (34 - a.val) * (34 - a.val) →
    (a.val = 6 ∨ a.val = 8 ∨ a.val = 10 ∨ a.val = 24 ∨ a.val = 26 ∨ a.val = 28) := by
  decide


theorem coreA_false (A B : Finset (Word 5)) (h : CoreA Estd A B) : False := by
  obtain ⟨h34, hev, hA28, hB28, hz⟩ := h
  -- Parseval
  have pA := parseval_set A
  have pB := parseval_set B
  have hsum : ∑ z : Word 5, (((A.card : ℤ) - 2 * (cnt1 A z : ℤ)) ^ 2 +
      ((B.card : ℤ) - 2 * (cnt1 B z : ℤ)) ^ 2) = 32 * (A.card : ℤ) + 32 * (B.card : ℤ) := by
    rw [Finset.sum_add_distrib, pA, pB]; norm_num
  have hbound : ∀ z : Word 5, (((A.card : ℤ) - 2 * (cnt1 A z : ℤ)) ^ 2 +
      ((B.card : ℤ) - 2 * (cnt1 B z : ℤ)) ^ 2) ≤
      (if z = 0 then ((A.card : ℤ) ^ 2 + (B.card : ℤ) ^ 2) else 0) + (Bf z : ℤ) := by
    intro z
    by_cases h0 : z = 0
    · subst h0
      rw [cnt1_zero, cnt1_zero]
      simp [Bf]
    · obtain ⟨c1, c2, c3, c4⟩ := hz z h0
      rw [if_neg h0]
      have hr : cnt1 Estd z = (Finset.univ.filter (fun i : Fin 5 => z i = 1)).card :=
        cnt1_Estd z
      have hB : (Bf z : ℤ) = (2 * (cnt1 Estd z : ℤ) - 2) ^ 2 := by
        unfold Bf
        rw [if_neg h0, ← hr]
        have h1 : 1 ≤ cnt1 Estd z := by omega
        push_cast [Nat.cast_sub h1]
        ring
      rw [hB, zero_add]
      have h34' : (A.card : ℤ) + (B.card : ℤ) = 34 := by exact_mod_cast h34
      have d1 : (18 : ℤ) ≤ cnt1 Estd z + cnt1 A z + cnt1 B z := by exact_mod_cast c1
      have d2 : (cnt1 A z : ℤ) + cnt1 B z ≤ 16 + cnt1 Estd z := by exact_mod_cast c2
      have d3 : (18 : ℤ) + cnt1 B z ≤ cnt1 Estd z + cnt1 A z + B.card := by exact_mod_cast c3
      have d4 : (cnt1 A z : ℤ) + B.card ≤ 16 + cnt1 Estd z + cnt1 B z := by exact_mod_cast c4
      have s1 : (((A.card : ℤ) - 2 * (cnt1 A z : ℤ)) + ((B.card : ℤ) - 2 * (cnt1 B z : ℤ))) ^ 2 ≤
          (2 * (cnt1 Estd z : ℤ) - 2) ^ 2 := by
        apply sq_le_sq' <;> linarith
      have s2 : (((A.card : ℤ) - 2 * (cnt1 A z : ℤ)) - ((B.card : ℤ) - 2 * (cnt1 B z : ℤ))) ^ 2 ≤
          (2 * (cnt1 Estd z : ℤ) - 2) ^ 2 := by
        apply sq_le_sq' <;> linarith
      nlinarith [s1, s2]
  have hle := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (Word 5))) => hbound z)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Word 5)] at hle
  simp only [Finset.mem_univ, if_true] at hle
  rw [← Nat.cast_sum, sumB] at hle
  have hq : 644 ≤ A.card * A.card + B.card * B.card := by
    have h34' : (A.card : ℤ) + (B.card : ℤ) = 34 := by exact_mod_cast h34
    have : (644 : ℤ) ≤ (A.card : ℤ) * A.card + (B.card : ℤ) * B.card := by
      push_cast at hle; nlinarith [hle]
    exact_mod_cast this
  have hB' : B.card = 34 - A.card := by omega
  have key := sizesA ⟨A.card, by omega⟩ hev hA28 (by show 34 - A.card ≤ 28; omega)
    (by show 644 ≤ A.card * A.card + (34 - A.card) * (34 - A.card); rw [← hB']; exact hq)

  have wA : ∀ z, z ≠ 0 → A.card + 2 ≤ 2 * cnt1 A z + 2 * cnt1 Estd z ∧
      2 * cnt1 A z + 2 ≤ A.card + 2 * cnt1 Estd z := by
    intro z h0; obtain ⟨c1, c2, c3, c4⟩ := hz z h0; omega
  have wB : ∀ z, z ≠ 0 → B.card + 2 ≤ 2 * cnt1 B z + 2 * cnt1 Estd z ∧
      2 * cnt1 B z + 2 ≤ B.card + 2 * cnt1 Estd z := by
    intro z h0; obtain ⟨c1, c2, c3, c4⟩ := hz z h0; omega
  have wc : ∀ S : Finset (Word 5), (∀ z, z ≠ 0 → S.card + 2 ≤ 2 * cnt1 S z + 2 * cnt1 Estd z ∧
      2 * cnt1 S z + 2 ≤ S.card + 2 * cnt1 Estd z) →
      ∀ z, z ≠ 0 → Sᶜ.card + 2 ≤ 2 * cnt1 Sᶜ z + 2 * cnt1 Estd z ∧
      2 * cnt1 Sᶜ z + 2 ≤ Sᶜ.card + 2 * cnt1 Estd z := by
    intro S hS z h0
    have := hS z h0
    have := cnt1_compl5 S z h0
    have := card_compl5 S
    omega
  have cA' := card_compl5 A
  have cB' := card_compl5 B
  change A.card = 6 ∨ A.card = 8 ∨ A.card = 10 ∨ A.card = 24 ∨ A.card = 26 ∨ A.card = 28 at key
  rcases key with k | k | k | k | k | k
  · exact smallA Bᶜ (Or.inl (by omega)) (wc B wB)
  · exact smallA A (Or.inr k) wA
  · exact smallA Bᶜ (Or.inr (by omega)) (wc B wB)
  · exact smallA Aᶜ (Or.inr (by omega)) (wc A wA)
  · exact smallA B (Or.inr (by omega)) wB
  · exact smallA Aᶜ (Or.inl (by omega)) (wc A wA)

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.coreA_false

import Binary73.Heavy71C.Word38








namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators


theorem par_dot {k : ℕ} (S : Finset (Word k)) (z : Word k) :
    dot z (∑ x ∈ S, x) = ((cnt1 S z : ℕ) : F) := by
  have h1 : dot z (∑ x ∈ S, x) = ∑ x ∈ S, dot z x := map_sum (dotL z) (fun x => x) S
  rw [h1]
  unfold cnt1
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rcases F_cases (dot z x) with h | h <;> simp [h]


def shiftK {k : ℕ} (S : Finset (Word k)) (t : Word k) : Finset (Word k) :=
  S.image (fun s => s + t)

theorem card_shiftK {k : ℕ} (S : Finset (Word k)) (t : Word k) : (shiftK S t).card = S.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem cntv_shiftK {k : ℕ} (S : Finset (Word k)) (t y : Word k) (v : F) :
    cntv (shiftK S t) y v = cntv S y (v + dot y t) := by
  unfold cntv shiftK
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
  congr 1
  ext s
  simp only [Finset.mem_filter, Function.comp_apply]
  rw [dot_add_right]
  have e : dot y s + dot y t + v = dot y s + (v + dot y t) := by ring
  rw [e]

theorem cnt1_shiftK {k : ℕ} (S : Finset (Word k)) (t y : Word k) :
    cnt1 (shiftK S t) y = cntv S y (dot y t) := by
  rw [← cntv_zero, cntv_shiftK, zero_add]

theorem card_univ_word (k : ℕ) : (Finset.univ : Finset (Word k)).card = 2 ^ k := by
  simp [Word, ZMod.card]


theorem cnt1_univ {k : ℕ} (z : Word k) (hz : z ≠ 0) :
    2 * cnt1 (Finset.univ : Finset (Word k)) z = 2 ^ k := by
  have h := char_orthogonal z
  rw [if_neg hz] at h
  have e : (∑ _x : Word k, (1 : ℤ)) = 2 ^ k := by
    rw [Finset.sum_const, card_univ_word]; simp
  have h2 : ∑ x : Word k, sign (dot x z) =
      (2 : ℤ) ^ k - 2 * (cnt1 (Finset.univ : Finset (Word k)) z : ℤ) := by
    unfold cnt1
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← e, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [dot_comm]
    rcases F_cases (dot z x) with h | h <;> simp [h, sign]
  have h3 : (2 * (cnt1 (Finset.univ : Finset (Word k)) z : ℤ)) = 2 ^ k := by linarith
  exact_mod_cast h3

theorem cnt1_univ5 (z : Word 5) (hz : z ≠ 0) : cnt1 (Finset.univ : Finset (Word 5)) z = 16 := by
  have := cnt1_univ z hz
  norm_num at this
  omega

theorem cntv_univ5 (z : Word 5) (hz : z ≠ 0) (v : F) :
    cntv (Finset.univ : Finset (Word 5)) z v = 16 := by
  have h1 := cnt1_univ5 z hz
  have h2 := cntv_one (Finset.univ : Finset (Word 5)) z
  rw [card_univ_word] at h2
  rcases F_cases v with rfl | rfl
  · rw [cntv_zero]; exact h1
  · norm_num at h2; omega


def adjL {k : ℕ} (g : Word k →ₗ[F] Word k) : Word k →ₗ[F] Word k where
  toFun := adj g
  map_add' a b := by funext i; exact dot_add_left a b _
  map_smul' c a := by
    funext i
    simp only [adj, dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)


noncomputable def adjE {k : ℕ} (g : Word k ≃ₗ[F] Word k) : Word k ≃ₗ[F] Word k :=
  LinearEquiv.ofBijective (adjL g.toLinearMap) (by
    have inj : Function.Injective (adjL g.toLinearMap) := by
      rw [← LinearMap.ker_eq_bot]
      apply LinearMap.ker_eq_bot'.mpr
      intro a ha
      by_contra hne
      exact adj_ne_zero g hne ha
    exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩)

theorem dot_adjE {k : ℕ} (g : Word k ≃ₗ[F] Word k) (x y : Word k) :
    dot (adjE g x) y = dot x (g y) :=
  (dot_adj g.toLinearMap x y).symm

theorem eq_of_dot {k : ℕ} {a b : Word k} (h : ∀ y, dot a y = dot b y) : a = b := by
  funext j
  have := h (Pi.single j 1)
  rwa [dot_single, dot_single] at this


def Estd : Finset (Word 5) := Finset.univ.image (fun i : Fin 5 => (Pi.single i 1 : Word 5))

theorem single_inj5 : Function.Injective (fun i : Fin 5 => (Pi.single i 1 : Word 5)) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [Pi.single_apply, hne] at this

theorem cnt1_Estd (z : Word 5) :
    cnt1 Estd z = (Finset.univ.filter (fun i : Fin 5 => z i = 1)).card := by
  unfold cnt1 Estd
  rw [Finset.filter_image, Finset.card_image_of_injective _ single_inj5]
  congr 1
  ext i
  simp [dot_single]


theorem frame5 (L5 : Finset (Word 5)) (hc : L5.card = 5) (h : ∀ y, y ≠ 0 → 1 ≤ cnt1 L5 y) :
    ∃ g : Word 5 ≃ₗ[F] Word 5, L5.image g = Estd := by
  classical
  let e : L5 ≃ Fin 5 := L5.equivFinOfCardEq hc
  let ℓ : Fin 5 → Word 5 := fun i => (e.symm i).val
  let A : Word 5 →ₗ[F] Word 5 :=
    { toFun := fun y i => dot y (ℓ i)
      map_add' := fun a b => by funext i; exact dot_add_left a b _
      map_smul' := fun c a => by
        funext i
        simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring) }
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    by_contra hne
    have h1 := h y hne
    have h0 : cnt1 L5 y = 0 := by
      unfold cnt1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      have hx0 : dot y x = 0 := by
        have h2 := congrFun hy (e ⟨x, hx⟩)
        change dot y (ℓ (e ⟨x, hx⟩)) = 0 at h2
        have h3 : ℓ (e ⟨x, hx⟩) = x := by simp [ℓ]
        rwa [h3] at h2
      rw [hx0]; decide
    omega
  let G : Word 5 ≃ₗ[F] Word 5 :=
    LinearEquiv.ofBijective A ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  have hg : ∀ i, adjE G.symm (ℓ i) = Pi.single i 1 := by
    intro i
    apply eq_of_dot
    intro y'
    rw [dot_adjE, dot_comm (Pi.single i 1) y', dot_single, dot_comm]
    have h2 : A (G.symm y') = y' := G.apply_symm_apply y'
    exact congrFun h2 i
  refine ⟨adjE G.symm, ?_⟩
  ext z
  simp only [Estd, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e ⟨x, hx⟩, ?_⟩
    have h3 : ℓ (e ⟨x, hx⟩) = x := by simp [ℓ]
    rw [← hg, h3]
  · rintro ⟨i, rfl⟩
    exact ⟨ℓ i, (e.symm i).property, hg i⟩

theorem cntv_insert {k : ℕ} (S : Finset (Word k)) (s : Word k) (hs : s ∉ S) (y : Word k) (v : F) :
    cntv (insert s S) y v = cntv S y v + if dot y s + v = 1 then 1 else 0 := by
  unfold cntv
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro hm
    exact hs (Finset.mem_filter.mp hm).1
  · rfl

theorem cnt1_insert {k : ℕ} (S : Finset (Word k)) (s : Word k) (hs : s ∉ S) (y : Word k) :
    cnt1 (insert s S) y = cnt1 S y + if dot y s = 1 then 1 else 0 := by
  have := cntv_insert S s hs y 0
  simpa [cntv_zero] using this

theorem mem_sl {k : ℕ} (S : Finset (Word (k + 1))) (c : F) (y : Word k) :
    y ∈ sl S c ↔ (Fin.cons c y : Word (k + 1)) ∈ S := by
  unfold sl
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, h0⟩, rfl⟩
    rw [← h0, Fin.cons_self_tail]
    exact ht
  · intro h
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem sl_insert {k : ℕ} (S : Finset (Word (k + 1))) (s : Word (k + 1)) (c : F) :
    sl (insert s S) c = if s 0 = c then insert (Fin.tail s) (sl S c) else sl S c := by
  unfold sl
  rw [Finset.filter_insert]
  split_ifs <;> simp [Finset.image_insert]

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.frame5
#print axioms Binary73.Heavy71C.cnt1_univ
#print axioms Binary73.Heavy71C.par_dot

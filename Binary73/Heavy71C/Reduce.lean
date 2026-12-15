import Binary73.Heavy71C.TypeB









namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators


def Pts (P : Finset (Word 7)) : Prop :=
  (0 : Word 7) ∉ P ∧ P.card = 71 ∧
  ∀ f, f ≠ 0 → 34 ≤ cnt1 P f ∧ cnt1 P f ≤ 60 ∧ cnt1 P f % 2 = 0

theorem Pts_image {P : Finset (Word 7)} (h : Pts P) (g : Word 7 ≃ₗ[F] Word 7) :
    Pts (P.image g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp h0
    have : x = 0 := g.injective (hgx.trans g.map_zero.symm)
    exact h.1 (this ▸ hx)
  · rw [Finset.card_image_of_injective _ g.injective]; exact h.2.1
  · intro a ha
    rw [cnt1_image]
    exact h.2.2 _ (adj_ne_zero g ha)


theorem griesmer_pts {k m n d : ℕ} (T : Finset (Word m)) (hn : T.card = n)
    (ι : Word k →ₗ[F] Word m) (hd : 0 < d) (h : ∀ y, y ≠ 0 → d ≤ cnt1 T (ι y)) :
    g k d ≤ n := by
  let e : T ≃ Fin n := T.equivFinOfCardEq hn
  let f := (encT T e).comp ι
  have hw : ∀ y, wt (f y) = cnt1 T (ι y) := fun y => wt_encT T e (ι y)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    by_contra hne
    have h1 := h y hne
    rw [← hw y, hy] at h1
    have h0 : wt (0 : Word n) = 0 := hammingNorm_zero
    omega
  have hr : rank f.range = k := by
    change Module.finrank F f.range = k
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  have hdist : HasMinDistanceAtLeast f.range d := by
    rintro _ ⟨y, rfl⟩ hne
    have hy : y ≠ 0 := by
      rintro rfl; exact hne f.map_zero
    have := h y hy
    rwa [← hw y] at this
  exact BinaryD26.griesmer_length hr hdist


def consL (k : ℕ) : Word k →ₗ[F] Word (k + 1) where
  toFun y := Fin.cons 0 y
  map_add' x y := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  map_smul' c x := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem S0_facts (P : Finset (Word 7)) (hP : Pts P) (h34 : (sl P 1).card = 34) :
    (sl P 0).card = 37 ∧ (0 : Word 6) ∉ sl P 0 ∧ ∀ a, a ≠ 0 → 17 ≤ cnt1 (sl P 0) a := by
  have hn := card_sl_add P
  refine ⟨by have := hP.2.1; omega, zero_notin_sl_zero hP.1, ?_⟩
  intro a ha
  have n0 : (Fin.cons 0 a : Word 7) ≠ 0 := fun h => ha (cons_eq_zero h).2
  have n1 : (Fin.cons 1 a : Word 7) ≠ 0 := fun h => absurd (cons_eq_zero h).1 (by decide)
  have w0 := (hP.2.2 _ n0).1
  have w1 := (hP.2.2 _ n1).1
  rw [cnt1_split] at w0 w1
  rw [cntv_zero] at w0
  have := cntv_one (sl P 1) a
  omega

theorem ins_par (n : ℕ) :
    (if (if n % 2 = 0 then (0 : F) else 1) = 1 then 1 else 0 : ℕ) = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem T_facts (S0 : Finset (Word 6)) (hS : ∀ a, a ≠ 0 → 17 ≤ cnt1 S0 a)
    (hs : (∑ x ∈ S0, x) ∉ S0) (a : Word 6) :
    cnt1 (insert (∑ x ∈ S0, x) S0) a % 2 = 0 ∧
      (a ≠ 0 → 18 ≤ cnt1 (insert (∑ x ∈ S0, x) S0) a) := by
  rw [cnt1_insert _ _ hs, par_dot, castF, ins_par]
  refine ⟨by omega, fun ha => ?_⟩
  have := hS a ha
  omega

theorem s_ne_zero (S0 : Finset (Word 6)) (hG : Good S0 37 17) : (∑ x ∈ S0, x) ≠ 0 := by
  obtain ⟨a, ha, hc⟩ := exists_cnt_eq (k := 6) hG (by norm_num) (by decide)
  intro h0
  have := par_dot S0 a
  rw [h0, hc, castF, dot_comm, dot_zero_left] at this
  exact absurd this (by decide)

theorem s_notin (S0 : Finset (Word 6)) (hG : Good S0 37 17) (s : Word 6)
    (hsd : ∑ x ∈ S0, x = s) (hne : s ≠ 0) : s ∉ S0 := by
  intro hs
  obtain ⟨gg, hgg⟩ := exists_coord (k := 5) s hne
  let ι : Word 5 →ₗ[F] Word 6 := gg.symm.toLinearMap.comp (consL 5)
  have hι : ∀ y, dot (ι y) s = 0 := by
    intro y
    rw [dot_comm, ← hgg]
    change gg (gg.symm (Fin.cons 0 y)) 0 = 0
    rw [gg.apply_symm_apply]
    rfl
  have hιne : ∀ y, y ≠ 0 → ι y ≠ 0 := by
    intro y hy h0
    have h1 : gg.symm (Fin.cons 0 y) = 0 := h0
    have h2 := congrArg gg h1
    rw [gg.apply_symm_apply, map_zero] at h2
    exact hy (cons_eq_zero h2).2
  have hcard : (S0.erase s).card = 36 := by rw [Finset.card_erase_of_mem hs, hG.2.1]
  have key : ∀ y, y ≠ 0 → 18 ≤ cnt1 (S0.erase s) (ι y) := by
    intro y hy
    have h17 := hG.2.2 _ (hιne y hy)
    have hp := par_dot S0 (ι y)
    rw [hsd, hι y, castF] at hp
    have hi := cnt1_insert (S0.erase s) s (Finset.notMem_erase s S0) (ι y)
    rw [Finset.insert_erase hs, hι y] at hi
    have e : (if (0 : F) = 1 then 1 else 0 : ℕ) = 0 := by decide
    rw [e] at hi
    split_ifs at hp with hpar
    · omega
    · exact absurd hp (by decide)
  have h1 := griesmer_pts (S0.erase s) hcard ι (by norm_num) key
  have g5 : g 5 18 = 37 := by decide
  omega


theorem weightF (P : Finset (Word 7)) (s : Word 6) (hs : s ∉ sl P 0) (c0 j : F) (z : Word 5) :
    cnt1 P (Fin.cons c0 (Fin.cons j z : Word 6) : Word 7) +
        (if j * s 0 + dot z (Fin.tail s) = 1 then 1 else 0) =
      cnt1 (sl (insert s (sl P 0)) 0) z + cntv (sl (insert s (sl P 0)) 1) z j +
        cntv (sl (sl P 1) 0) z c0 + cntv (sl (sl P 1) 1) z (c0 + j) := by
  rw [cnt1_split, cntv_split, ← cnt1_split (insert s (sl P 0)) j z, cnt1_insert _ _ hs, dot_cons]
  ring

theorem f00 : (0 : F) + 0 = 0 := by decide
theorem f10 : (1 : F) + 0 = 1 := by decide
theorem f01 : (0 : F) + 1 = 1 := by decide


theorem final (P : Finset (Word 7)) (hP : Pts P) (h34 : (sl P 1).card = 34)
    (s : Word 6) (hsd : ∑ x ∈ sl P 0, x = s) (hs : s ∉ sl P 0)
    (h32 : (sl (insert s (sl P 0)) 1).card = 32) : False := by
  obtain ⟨h37, _, h17⟩ := S0_facts P hP h34
  have hT : ∀ a : Word 6, cnt1 (insert s (sl P 0)) a % 2 = 0 ∧
      (a ≠ 0 → 18 ≤ cnt1 (insert s (sl P 0)) a) := by
    intro a
    have := T_facts (sl P 0) h17 (by rw [hsd]; exact hs) a
    rw [hsd] at this
    exact this
  have hTc : (insert s (sl P 0)).card = 38 := by rw [Finset.card_insert_of_notMem hs, h37]
  have hU : sl (insert s (sl P 0)) 1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [h32, ← Finset.card_univ, card_univ_word]
    norm_num
  obtain ⟨L, hL⟩ : ∃ L, sl (insert s (sl P 0)) 0 = L := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, sl (sl P 1) 0 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, sl (sl P 1) 1 = B := ⟨_, rfl⟩
  have hLc : L.card = 6 := by
    have := card_sl_add (insert s (sl P 0))
    rw [hL, h32, hTc] at this
    omega
  have hAB : A.card + B.card = 34 := by
    have := card_sl_add (sl P 1)
    rw [hA, hB, h34] at this
    exact this
  have W : ∀ (c0 j : F) (z : Word 5),
      cnt1 P (Fin.cons c0 (Fin.cons j z : Word 6) : Word 7) +
          (if j * s 0 + dot z (Fin.tail s) = 1 then 1 else 0) =
        cnt1 L z + cntv (Finset.univ : Finset (Word 5)) z j + cntv A z c0 +
          cntv B z (c0 + j) := by
    intro c0 j z
    have := weightF P s hs c0 j z
    rw [hL, hU, hA, hB] at this
    exact this
  have hPw : ∀ (c0 j : F) (z : Word 5), (c0 ≠ 0 ∨ j ≠ 0 ∨ z ≠ 0) →
      34 ≤ cnt1 P (Fin.cons c0 (Fin.cons j z : Word 6) : Word 7) ∧
      cnt1 P (Fin.cons c0 (Fin.cons j z : Word 6) : Word 7) ≤ 60 ∧
      cnt1 P (Fin.cons c0 (Fin.cons j z : Word 6) : Word 7) % 2 = 0 := by
    intro c0 j z hne
    apply hP.2.2
    intro h0
    obtain ⟨e1, e2⟩ := cons_eq_zero h0
    obtain ⟨e3, e4⟩ := cons_eq_zero e2
    rcases hne with h | h | h
    · exact h e1
    · exact h e3
    · exact h e4
  have hLz : ∀ z : Word 5, z ≠ 0 → 2 ≤ cnt1 L z ∧ cnt1 L z % 2 = 0 := by
    intro z hz
    have n0 : (Fin.cons 0 z : Word 6) ≠ 0 := fun h => hz (cons_eq_zero h).2
    obtain ⟨t1, t2⟩ := hT (Fin.cons 0 z)
    have t3 := t2 n0
    rw [cnt1_split, hL, hU, cntv_univ5 z hz] at t1 t3
    omega
  have hLev : ∀ z, cnt1 L z % 2 = 0 := by
    intro z
    by_cases hz : z = 0
    · rw [hz, cnt1_zero]
    · exact (hLz z hz).2
  have u1 : cntv (Finset.univ : Finset (Word 5)) 0 1 = 32 := by
    have := cntv_one (Finset.univ : Finset (Word 5)) 0
    rw [cnt1_zero, card_univ_word] at this
    have e : (2 : ℕ) ^ 5 = 32 := by norm_num
    omega
  have z0 : ∀ X : Finset (Word 5), cntv X 0 0 = 0 ∧ cntv X 0 1 = X.card := by
    intro X
    have := cntv_one X 0
    rw [cnt1_zero] at this
    exact ⟨by rw [cntv_zero, cnt1_zero], by omega⟩
  have one_ne : (1 : F) ≠ 0 := by decide
  rcases F_cases (s 0) with hs0 | hs0
  ·         
    have hsL : Fin.tail s ∈ L := by
      rw [← hL, mem_sl]
      have : (Fin.cons 0 (Fin.tail s) : Word 6) = s := by
        rw [← hs0]; exact Fin.cons_self_tail s
      rw [this]
      exact Finset.mem_insert_self _ _
    have hns := Finset.notMem_erase (Fin.tail s) L
    have hins := Finset.insert_erase hsL
    have hr : ∀ z, cnt1 L z = cnt1 (L.erase (Fin.tail s)) z +
        if dot z (Fin.tail s) = 1 then 1 else 0 := by
      intro z
      have := cnt1_insert (L.erase (Fin.tail s)) (Fin.tail s) hns z
      rw [hins] at this
      exact this
    have W' : ∀ (c0 j : F) (z : Word 5),
        cnt1 P (Fin.cons c0 (Fin.cons j z : Word 6) : Word 7) =
          cnt1 (L.erase (Fin.tail s)) z + cntv (Finset.univ : Finset (Word 5)) z j +
            cntv A z c0 + cntv B z (c0 + j) := by
      intro c0 j z
      have h1 := W c0 j z
      rw [hs0, mul_zero, zero_add, hr z] at h1
      have h2 : cnt1 P (Fin.cons c0 (Fin.cons j z : Word 6) : Word 7) +
          (if dot z (Fin.tail s) = 1 then 1 else 0) =
          (cnt1 (L.erase (Fin.tail s)) z + cntv (Finset.univ : Finset (Word 5)) z j +
            cntv A z c0 + cntv B z (c0 + j)) + (if dot z (Fin.tail s) = 1 then 1 else 0) := by
        rw [h1]; ring
      exact Nat.add_right_cancel h2
    have eA : A.card % 2 = 0 ∧ A.card ≤ 28 := by
      have w := hPw 1 1 0 (Or.inl one_ne)
      rw [W' 1 1 0, cnt1_zero, u1, (z0 A).2, one_add_one_F, (z0 B).1] at w
      omega
    have eB : B.card ≤ 28 := by
      have w := hPw 0 1 0 (Or.inr (Or.inl one_ne))
      rw [W' 0 1 0, cnt1_zero, u1, (z0 A).1, f01, (z0 B).2] at w
      omega
    apply typeA_false (L.erase (Fin.tail s)) A B (by rw [Finset.card_erase_of_mem hsL, hLc])
    · intro y hy
      have h2 := (hLz y hy).1
      have h3 := hr y
      split_ifs at h3 <;> omega
    · refine ⟨hAB, eA.1, eA.2, eB, ?_⟩
      intro z hz
      have w00 := (hPw 0 0 z (Or.inr (Or.inr hz))).1
      have w10 := (hPw 1 0 z (Or.inr (Or.inr hz))).1
      have w01 := (hPw 0 1 z (Or.inr (Or.inr hz))).1
      have w11 := (hPw 1 1 z (Or.inr (Or.inr hz))).1
      rw [W' 0 0 z, cntv_univ5 z hz, f00] at w00
      rw [W' 1 0 z, cntv_univ5 z hz, f10] at w10
      rw [W' 0 1 z, cntv_univ5 z hz, f01] at w01
      rw [W' 1 1 z, cntv_univ5 z hz, one_add_one_F] at w11
      have a0 := cntv_zero A z
      have b0 := cntv_zero B z
      have a1 := cntv_one A z
      have b1 := cntv_one B z
      refine ⟨by omega, by omega, by omega, by omega⟩
  ·         
    apply typeB_false L A (shiftK B (Fin.tail s)) hLc (fun y hy => (hLz y hy).1) hLev
    refine ⟨by rw [card_shiftK]; exact hAB, ?_, ?_⟩
    · have w := (hPw 1 1 0 (Or.inl one_ne)).2.2
      have e := W 1 1 0
      rw [hs0, dot_zero_left, cnt1_zero, u1, (z0 A).2, one_add_one_F, (z0 B).1] at e
      have d : (if (1 : F) * 1 + 0 = 1 then 1 else 0 : ℕ) = 1 := by decide
      rw [d] at e
      omega
    · intro z hz c
      simp only [cntv_shiftK]
      obtain ⟨hl2, hlev⟩ := hLz z hz
      have w0 := hPw c 0 z (Or.inr (Or.inr hz))
      have w1 := hPw c 1 z (Or.inr (Or.inr hz))
      have e0 := W c 0 z
      have e1 := W c 1 z
      rcases F_cases (dot z (Fin.tail s)) with he | he
      · rw [hs0, he, cntv_univ5 z hz, add_zero c] at e0
        rw [hs0, he, cntv_univ5 z hz] at e1
        rw [show (if (0 : F) * 1 + 0 = 1 then 1 else 0 : ℕ) = 0 from by decide] at e0
        rw [show (if (1 : F) * 1 + 0 = 1 then 1 else 0 : ℕ) = 1 from by decide] at e1
        rw [he, add_zero c, add_zero (c + 1)]
        omega
      · rw [hs0, he, cntv_univ5 z hz, add_zero c] at e0
        rw [hs0, he, cntv_univ5 z hz] at e1
        rw [show (if (0 : F) * 1 + 1 = 1 then 1 else 0 : ℕ) = 1 from by decide] at e0
        rw [show (if (1 : F) * 1 + 1 = 1 then 1 else 0 : ℕ) = 0 from by decide] at e1
        have e2 : c + 1 + 1 = c := by rw [add_assoc, one_add_one_F, add_zero]
        rw [he, e2]
        omega


theorem points71 (P : Finset (Word 7)) (h0 : (0 : Word 7) ∉ P) (hc : P.card = 71)
    (hmin : ∀ f, f ≠ 0 → 34 ≤ cnt1 P f) (hev : ∀ f, cnt1 P f % 2 = 0)
    (h34 : ∃ f, cnt1 P f = 34) : ∃ f, 62 ≤ cnt1 P f := by
  by_contra hno
  have hle : ∀ f, cnt1 P f ≤ 60 := by
    intro f
    have := hev f
    by_contra h
    exact hno ⟨f, by omega⟩
  have hP : Pts P := ⟨h0, hc, fun f hf => ⟨hmin f hf, hle f, hev f⟩⟩
  obtain ⟨f0, hf0⟩ := h34
  have hf0ne : f0 ≠ 0 := by
    rintro rfl
    rw [cnt1_zero] at hf0
    omega
  obtain ⟨g0, hg0⟩ := exists_coord (k := 6) f0 hf0ne
  have hP1 := Pts_image hP g0
  have h34' : (sl (P.image g0) 1).card = 34 := (card_sl_coord P g0 f0 hg0).trans hf0
  obtain ⟨h37, hz0, h17⟩ := S0_facts _ hP1 h34'
  have hG : Good (sl (P.image g0) 0) 37 17 := ⟨hz0, h37, h17⟩
  have hsne := s_ne_zero _ hG
  have hsn := s_notin _ hG _ rfl hsne
  have hGT : Good (insert (∑ x ∈ sl (P.image g0) 0, x) (sl (P.image g0) 0)) 38 18 := by
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hsn, h37],
      fun a ha => (T_facts _ h17 hsn a).2 ha⟩
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hsne h.symm
    · exact hz0 h
  obtain ⟨a2, ha2⟩ := word38 _ hGT
  have ha2ne : a2 ≠ 0 := by
    rintro rfl
    rw [cnt1_zero] at ha2
    omega
  obtain ⟨g2, hg2⟩ := exists_coord (k := 5) a2 ha2ne
  have hP2 := Pts_image hP1 (liftTail g2)
  have e0 := sl_image_liftTail (P.image g0) g2 0
  have e1 := sl_image_liftTail (P.image g0) g2 1
  have hsum : ∑ x ∈ (sl (P.image g0) 0).image g2, x = g2 (∑ x ∈ sl (P.image g0) 0, x) := by
    rw [Finset.sum_image (fun a _ b _ hab => g2.injective hab)]
    exact (map_sum g2 (fun x => x) _).symm
  apply final _ hP2 (by rw [e1, Finset.card_image_of_injective _ g2.injective]; exact h34')
    (g2 (∑ x ∈ sl (P.image g0) 0, x)) (by rw [e0]; exact hsum)
  · rw [e0]
    intro hm
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hm
    exact hsn (g2.injective hgx ▸ hx)
  · rw [e0, ← Finset.image_insert]
    exact (card_sl_coord _ g2 a2 hg2).trans ha2

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.points71

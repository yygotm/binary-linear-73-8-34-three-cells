import Binary73.Heavy71C.Blocks








namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators

theorem cons_eq_zero {k : ℕ} {α : F} {y : Word k} (h : (Fin.cons α y : Word (k + 1)) = 0) :
    α = 0 ∧ y = 0 :=
  ⟨by simpa using congrFun h 0, by funext i; simpa using congrFun h i.succ⟩

theorem cnt1_zero {k : ℕ} (S : Finset (Word k)) : cnt1 S (0 : Word k) = 0 := by
  unfold cnt1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _
  rw [dot_zero_left]
  decide

theorem card_sl_add {k : ℕ} (T : Finset (Word (k + 1))) :
    (sl T 0).card + (sl T 1).card = T.card := by
  rw [card_sl, card_sl, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro t _
  rcases F_cases (t 0) with h | h <;> rw [h] <;> decide

theorem cnt1_split {k : ℕ} (T : Finset (Word (k + 1))) (α : F) (y : Word k) :
    cnt1 T (Fin.cons α y : Word (k + 1)) = cnt1 (sl T 0) y + cntv (sl T 1) y α := by
  rw [← cntv_zero, cntv_split, cntv_zero, zero_add]

theorem sl_image_liftTail {k : ℕ} (T : Finset (Word (k + 1))) (gg : Word k ≃ₗ[F] Word k) (c : F) :
    sl (T.image (liftTail gg)) c = (sl T c).image gg := by
  ext y
  simp only [sl, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨⟨x, hx, rfl⟩, ht0⟩, rfl⟩
    exact ⟨Fin.tail x, ⟨x, ⟨hx, ht0⟩, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨x, ⟨hx, hx0⟩, rfl⟩, rfl⟩
    exact ⟨liftTail gg x, ⟨⟨x, hx, rfl⟩, hx0⟩, rfl⟩

theorem card_sl_coord {k : ℕ} (T : Finset (Word (k + 1))) (gg : Word (k + 1) ≃ₗ[F] Word (k + 1))
    (a : Word (k + 1)) (h : ∀ x, gg x 0 = dot a x) : (sl (T.image gg) 1).card = cnt1 T a := by
  rw [card_sl, Finset.filter_image, Finset.card_image_of_injective _ gg.injective]
  unfold cnt1
  congr 1
  ext x
  simp only [Finset.mem_filter, Function.comp_apply]
  rw [← h x]

theorem Wf_eq (T : Finset (Word 6)) (α β : F) (y : Word 4) :
    cnt1 T (Fin.cons α (Fin.cons β y : Word 5) : Word 6) =
      Wf (sl (sl T 0) 0) (sl (sl T 1) 1) (sl (sl T 1) 0) (sl (sl T 0) 1) α β y := by
  unfold Wf
  rw [cnt1_split, cnt1_split, cntv_split]
  omega

theorem lookup_lt (l : List (ℕ × ℕ)) (N : ℕ) (hN : 0 < N) (h : ∀ p ∈ l, p.2 < N) (m : ℕ) :
    (l.lookup m).getD 0 < N := by
  induction l with
  | nil => simpa [List.lookup] using hN
  | cons p t ih =>
    have ht : ∀ q ∈ t, q.2 < N := fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨k, v⟩ := p
    unfold List.lookup
    split
    · exact h (k, v) (by simp)
    · exact ih ht

theorem tab11_lt : ∀ p ∈ tab11, p.2 < 65536 := by decide +kernel

theorem ite_lt16 (b : Bool) (c : ℕ) (hc : c < 16) : (if b then c else 0) < 16 := by
  split <;> omega


theorem norm11 (S : Finset (Word 4)) (hv : valid11 (maskOf S) = true) :
    ∃ L : Word 4 ≃ₗ[F] Word 4, ∀ y : Fin 16, cnt1 (S.image L) (cube4 y) = r y.val := by
  have hk := chk11_all _ (maskOf_lt S)
  unfold chk11 at hk
  rw [hv] at hk
  simp only [Bool.not_true, Bool.false_or] at hk
  have hw : wit11 (maskOf S) < 65536 := lookup_lt tab11 65536 (by norm_num) tab11_lt _
  obtain ⟨w, hwdef⟩ : ∃ w, w = wit11 (maskOf S) := ⟨_, rfl⟩
  rw [← hwdef] at hk hw
  unfold okWit at hk
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hk
  obtain ⟨hinj, himg⟩ := hk
  have hlt : ∀ x : ℕ, lin (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) x < 16 := by
    intro x
    unfold lin
    exact xor_lt16 _ _ (xor_lt16 _ _ (xor_lt16 _ _ (ite_lt16 _ _ (by omega))
      (ite_lt16 _ _ (by omega))) (ite_lt16 _ _ (by omega))) (ite_lt16 _ _ (by omega))
  have hL : ∀ x : Fin 16, linL (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) (cube4 x) =
      cube4 ⟨lin (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) x.val, hlt x.val⟩ :=
    fun x => linL_cube4 _ _ _ _ x
  have inj : Function.Injective (linL (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096)) := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv0
    obtain ⟨x, rfl⟩ := cube4_bij.2 v
    rw [hL] at hv0
    have h0 := congrArg Fin.val (cube4_inj _ 0 (hv0.trans cube4_zero.symm))
    change lin (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) x.val = 0 at h0
    have hx : x = 0 := by
      by_contra hne
      have hpos : x.val ≠ 0 := fun h => hne (Fin.ext h)
      have h1 := hinj (x.val - 1) (List.mem_range.mpr (by omega))
      rw [show x.val - 1 + 1 = x.val by omega, h0] at h1
      simp at h1
    rw [hx]; exact cube4_zero
  let L : Word 4 ≃ₗ[F] Word 4 :=
    LinearEquiv.ofBijective _ ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  have key : ∀ j : Fin 16, (maskOf (S.image L)).testBit j.val = R0m.testBit j.val := by
    intro j
    obtain ⟨x, hx⟩ := cube4_bij.2 (L.symm (cube4 j))
    have e' : L (cube4 x) = cube4 j := by rw [hx]; exact L.apply_symm_apply _
    have e : linL (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) (cube4 x) = cube4 j := e'
    rw [hL] at e
    have hj : lin (w % 16) (w / 16 % 16) (w / 256 % 16) (w / 4096) x.val = j.val :=
      congrArg Fin.val (cube4_inj _ _ e)
    have hm := beq_iff_eq.mp (himg x.val (List.mem_range.mpr x.isLt))
    have mem : (cube4 j ∈ S.image L) ↔ cube4 x ∈ S := by
      constructor
      · intro h
        obtain ⟨s, hs, hsj⟩ := Finset.mem_image.mp h
        have : s = cube4 x := by rw [hx, ← hsj]; exact (L.symm_apply_apply s).symm
        exact this ▸ hs
      · intro h
        exact Finset.mem_image.mpr ⟨cube4 x, h, e'⟩
    rw [testBit_maskOf, ← hj, hm, testBit_maskOf S x]
    exact decide_eq_decide.mpr mem
  refine ⟨L, fun y => ?_⟩
  rw [← ones_maskOf, ones_congr key]
  rfl


theorem word38_blocks (T : Finset (Word 6)) (hT : Good T 38 18) (h0 : (sl T 0).card = 20)
    (hC : (sl (sl T 0) 1).card = 9) : ∃ a : Word 6, cnt1 T a = 32 := by
  have hP : PW (sl (sl T 0) 0) (sl (sl T 1) 1) (sl (sl T 1) 0) (sl (sl T 0) 1) := by
    intro α β y hne
    rw [← Wf_eq]
    apply hT.2.2
    intro h
    have h1 := cons_eq_zero h
    have h2 := cons_eq_zero h1.2
    exact hne ⟨h1.1, h2.1, h2.2⟩
  have c38 := card_sl_add T
  rw [hT.2.1] at c38
  have c00 := card_sl_add (sl T 0)
  have cAB := card_sl_add (sl T 1)
  have wA := hP 0 1 0 (fun h => absurd h.2.1 (by decide))
  have wB := hP 1 1 0 (fun h => absurd h.2.1 (by decide))
  have eA := cntv_one (sl (sl T 1) 1) 0
  have eB := cntv_one (sl (sl T 1) 0) 0
  have eC := cntv_one (sl (sl T 0) 1) 0
  rw [cnt1_zero] at eA eB eC
  simp only [Wf, zero_add, one_add_one_F, cntv_zero, cnt1_zero] at wA wB
  have hA : (sl (sl T 1) 1).card = 9 := by omega
  have hB : (sl (sl T 1) 0).card = 9 := by omega
  have h11 : (sl (sl T 0) 0).card = 11 := by omega
  have z00 : (0 : Word 4) ∉ sl (sl T 0) 0 := zero_notin_sl_zero (zero_notin_sl_zero hT.1)
  have hv : valid11 (maskOf (sl (sl T 0) 0)) = true := by
    have t0 : (maskOf (sl (sl T 0) 0)).testBit 0 = false := by
      have := testBit_maskOf (sl (sl T 0) 0) 0
      rw [cube4_zero] at this
      simpa [z00] using this
    have hall : (List.range 15).all
        (fun i => decide (5 ≤ ones (maskOf (sl (sl T 0) 0)) (i + 1))) = true := by
      rw [List.all_eq_true]
      intro i hi
      have hi' := List.mem_range.mp hi
      have hne : (⟨i + 1, by omega⟩ : Fin 16) ≠ 0 := by
        intro h0
        have := congrArg Fin.val h0
        simp at this
      have e := ones_maskOf (sl (sl T 0) 0) ⟨i + 1, by omega⟩
      change ones (maskOf (sl (sl T 0) 0)) (i + 1) = _ at e
      have h4 := four_ineq hA hB hC hP (cube4 ⟨i + 1, by omega⟩) (cube4_ne_zero hne)
      rw [decide_eq_true_eq, e]
      omega
    unfold valid11
    rw [cnt_maskOf, h11, t0, hall]
    rfl
  obtain ⟨L, hR⟩ := norm11 _ hv
  have ci : ∀ S : Finset (Word 4), (S.image L).card = S.card :=
    fun S => Finset.card_image_of_injective _ L.injective
  obtain ⟨α, β, y, h⟩ := blocks32R ((ci _).trans hA) ((ci _).trans hB) ((ci _).trans hC) hR
    (PW_image hP L)
  rw [Wf_image, ← Wf_eq] at h
  exact ⟨_, h⟩


theorem word38 (T : Finset (Word 6)) (hT : Good T 38 18) : ∃ a : Word 6, cnt1 T a = 32 := by
  obtain ⟨a1, ha1, hc1⟩ := exists_cnt_eq (k := 6) hT (by norm_num) (by decide)
  obtain ⟨g1, hg1⟩ := exists_coord (k := 5) a1 ha1
  have hT1 := good_image hT g1
  have h18 : (sl (T.image g1) 1).card = 18 := (card_sl_coord T g1 a1 hg1).trans hc1
  suffices hs : ∃ a : Word 6, cnt1 (T.image g1) a = 32 by
    obtain ⟨a, h⟩ := hs
    rw [cnt1_image] at h
    exact ⟨_, h⟩
  generalize T.image g1 = T1 at hT1 h18 ⊢
  have c38 := card_sl_add T1
  rw [hT1.2.1] at c38
  have h20 : (sl T1 0).card = 20 := by omega
  have hU : Good (sl T1 0) 20 9 := by
    refine ⟨zero_notin_sl_zero hT1.1, h20, fun b hb => ?_⟩
    have e0 := cnt1_split T1 0 b
    have e1 := cnt1_split T1 1 b
    have w0 := hT1.2.2 (Fin.cons 0 b) (fun h => hb (cons_eq_zero h).2)
    have w1 := hT1.2.2 (Fin.cons 1 b) (fun h => hb (cons_eq_zero h).2)
    have s := cntv_one (sl T1 1) b
    rw [cntv_zero] at e0
    omega
  obtain ⟨b, hb, hcb⟩ := exists_cnt_eq (k := 5) hU (by norm_num) (by decide)
  obtain ⟨g2, hg2⟩ := exists_coord (k := 4) b hb
  have hT2 := good_image hT1 (liftTail g2)
  have s0 := sl_image_liftTail T1 g2 0
  have h20' : (sl (T1.image (liftTail g2)) 0).card = 20 := by
    rw [s0, Finset.card_image_of_injective _ g2.injective]; exact h20
  have hC9 : (sl (sl (T1.image (liftTail g2)) 0) 1).card = 9 := by
    rw [s0]; exact (card_sl_coord _ g2 b hg2).trans hcb
  obtain ⟨a, h⟩ := word38_blocks _ hT2 h20' hC9
  rw [cnt1_image] at h
  exact ⟨_, h⟩

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.word38

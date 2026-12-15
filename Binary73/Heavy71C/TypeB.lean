import Binary73.Heavy71C.TypeA
import Binary73.Heavy71C.CompBO
import Binary73.Heavy71C.CompBE
import Binary73.Heavy71C.CompBJ0
import Binary73.Heavy71C.CompBJ1
import Binary73.Heavy71C.CompBJ2
import Binary73.Heavy71C.CompBJ3
import Binary73.Heavy71C.CompBF0
import Binary73.Heavy71C.CompBF1








namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators

set_option maxRecDepth 100000


def CoreB (Lf A B : Finset (Word 5)) : Prop :=
  A.card + B.card = 34 ∧ A.card % 2 = 1 ∧
  ∀ z, z ≠ 0 → ∀ c : F,
    18 ≤ cnt1 Lf z + cntv A z c + cntv B z c ∧
    (cntv A z c + cntv B z c) % 2 = 0 ∧
    19 ≤ cnt1 Lf z + cntv A z c + cntv B z (c + 1)

theorem CoreB_image {Lf A B : Finset (Word 5)} (h : CoreB Lf A B) (g : Word 5 ≃ₗ[F] Word 5) :
    CoreB (Lf.image g) (A.image g) (B.image g) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ci : ∀ S : Finset (Word 5), (S.image g).card = S.card :=
    fun S => Finset.card_image_of_injective _ g.injective
  refine ⟨by rw [ci, ci]; exact h1, by rw [ci]; exact h2, ?_⟩
  intro z hz c
  simp only [cnt1_image, cntv_image]
  exact h3 _ (adj_ne_zero g hz) c

theorem CoreB_shift {Lf A B : Finset (Word 5)} (h : CoreB Lf A B) (t : Word 5) :
    CoreB Lf (shiftK A t) (shiftK B t) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [card_shiftK, card_shiftK]; exact h1, by rw [card_shiftK]; exact h2, ?_⟩
  intro z hz c
  simp only [cntv_shiftK]
  have e : c + 1 + dot z t = (c + dot z t) + 1 := by ring
  rw [e]
  exact h3 z hz (c + dot z t)

theorem castF (n : ℕ) : ((n : ℕ) : F) = if n % 2 = 0 then 0 else 1 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]


theorem coreB_norm {Lf A B : Finset (Word 5)} (h : CoreB Lf A B) :
    ∃ A' B', CoreB Lf A' B' ∧ ∀ z, cnt1 A' z % 2 = 0 := by
  refine ⟨shiftK A (∑ x ∈ A, x), shiftK B (∑ x ∈ A, x), CoreB_shift h _, ?_⟩
  intro z
  rw [cnt1_shiftK, par_dot, castF]
  have h1 := cntv_one A z
  have hodd := h.2.1
  split_ifs with he
  · rw [cntv_zero]; exact he
  · omega



def e05 : Word 5 := Pi.single 0 1
def u5 : Word 5 := fun i => if i = 0 then 0 else 1
def one5 : Word 5 := fun _ => 1

/-- `x ↦ x + (x₁+x₂+x₃+x₄)·e₀`. -/
def Rlin : Word 5 →ₗ[F] Word 5 := LinearMap.id + (dotL u5).smulRight e05

theorem Rlin_apply (x : Word 5) : Rlin x = x + dot u5 x • e05 := rfl

theorem FF_add_self (a : F) : a + a = 0 := by revert a; decide

theorem Rlin_invol : Function.Involutive Rlin := by
  intro x
  have h0 : dot u5 e05 = 0 := by
    unfold e05; rw [dot_single]; rfl
  have hd : dot u5 (Rlin x) = dot u5 x := by
    rw [Rlin_apply, dot_add_right]
    have : dot u5 (dot u5 x • e05) = dot u5 x * dot u5 e05 :=
      (dotL u5).map_smul (dot u5 x) e05
    rw [this, h0, mul_zero, add_zero]
  rw [Rlin_apply, hd, Rlin_apply, add_assoc, ← add_smul, FF_add_self, zero_smul, add_zero]

noncomputable def Rω : Word 5 ≃ₗ[F] Word 5 :=
  LinearEquiv.ofBijective Rlin Rlin_invol.bijective

theorem Rω_apply (x : Word 5) : Rω x = Rlin x := rfl


noncomputable def Fω : Finset (Word 5) := (insert one5 Estd).image Rω

theorem one5_notin : one5 ∉ Estd := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  have h0 := congrFun hi 0
  have h1 := congrFun hi 1
  simp only [one5, Pi.single_apply] at h0 h1
  by_cases c0 : (0 : Fin 5) = i
  · have c1 : ¬ (1 : Fin 5) = i := by rw [← c0]; decide
    rw [if_neg c1] at h1
    exact absurd h1 (by decide)
  · rw [if_neg c0] at h0
    exact absurd h0 (by decide)

theorem cnt1_Fω (z : Word 5) :
    cnt1 Fω z = (Finset.univ.filter (fun i : Fin 5 => dot z (Rlin (Pi.single i 1)) = 1)).card +
      (if dot z (Rlin one5) = 1 then 1 else 0) := by
  unfold Fω
  rw [cnt1_image, cnt1_insert _ _ one5_notin, cnt1_Estd, ← dot_adj]
  rfl

theorem tabω : ∀ (al : Bool) (w : Fin 16),
    (Finset.univ.filter (fun i : Fin 5 =>
        dot (Fin.cons (toF al) (cube4 w) : Word 5) (Rlin (Pi.single i 1)) = 1)).card +
      (if dot (Fin.cons (toF al) (cube4 w) : Word 5) (Rlin one5) = 1 then 1 else 0) =
      cA 0 33047 al w.val := by decide +kernel

theorem cnt1_Fω_blk (al : Bool) (w : Fin 16) :
    cnt1 Fω (Fin.cons (toF al) (cube4 w) : Word 5) = cA 0 33047 al w.val := by
  rw [cnt1_Fω]; exact tabω al w

theorem FF_eq_of_add (a b : F) (h : a + b = 0) : a = b := by revert a b; decide


theorem frame6 (L : Finset (Word 5)) (hc : L.card = 6) (h2 : ∀ y, y ≠ 0 → 2 ≤ cnt1 L y)
    (hev : ∀ y, cnt1 L y % 2 = 0) : ∃ g : Word 5 ≃ₗ[F] Word 5, L.image g = Fω := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, s ∈ L := Finset.card_pos.mp (by omega)
  have hsum : ∑ x ∈ L, x = 0 := by
    apply eq_zero_of_dot
    intro x
    rw [dot_comm, par_dot, castF, if_pos (hev x)]
  have hns : s ∉ L.erase s := Finset.notMem_erase s L
  have hins : insert s (L.erase s) = L := Finset.insert_erase hs
  have h5 : (L.erase s).card = 5 := by rw [Finset.card_erase_of_mem hs, hc]
  have h1 : ∀ y, y ≠ 0 → 1 ≤ cnt1 (L.erase s) y := by
    intro y hy
    have a := h2 y hy
    have b := cnt1_insert (L.erase s) s hns y
    rw [hins] at b
    split_ifs at b <;> omega
  obtain ⟨g1, hg1⟩ := frame5 (L.erase s) h5 h1
  have hs' : s = ∑ x ∈ L.erase s, x := by
    have e := Finset.add_sum_erase L (fun x => x) hs
    rw [hsum] at e
    funext j
    have ej := congrFun e j
    exact FF_eq_of_add _ _ ej
  have hgs : g1 s = one5 := by
    have e1 : g1 s = ∑ x ∈ L.erase s, g1 x := by
      conv_lhs => rw [hs']
      exact map_sum g1 (fun x => x) (L.erase s)
    have e2 : ∑ x ∈ L.erase s, g1 x = ∑ y ∈ (L.erase s).image g1, y := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact g1.injective hab
    rw [e1, e2, hg1]
    unfold Estd
    rw [Finset.sum_image (fun a _ b _ hab => single_inj5 hab)]
    funext j
    simp [one5, Finset.sum_apply, Pi.single_apply]
  refine ⟨g1.trans Rω, ?_⟩
  have e3 : L.image (g1.trans Rω) = (L.image g1).image Rω := by
    rw [Finset.image_image]; rfl
  rw [e3, ← hins, Finset.image_insert, hg1, hgs]
  rfl



theorem chunk_cover {α : Type} (l : List α) (c : ℕ) (hc : 0 < c) (x : α) (hx : x ∈ l) :
    ∃ k, c * k < l.length ∧ x ∈ (l.drop (c * k)).take c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := Nat.div_add_mod i c
  have h2 := Nat.mod_lt i hc
  refine ⟨i / c, by omega, ?_⟩
  rw [List.mem_iff_getElem]
  refine ⟨i % c, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · simp [h1]

theorem LOS_len : LOS.length = 1208 := by decide +kernel
theorem AdmS_len : AdmS.length = 418 := by decide +kernel

theorem joinChunk_all (k : ℕ) (hk : k < 121) : joinChunk k = true := by
  interval_cases k
  exacts [joinChunk_0, joinChunk_1, joinChunk_2, joinChunk_3, joinChunk_4, joinChunk_5, joinChunk_6, joinChunk_7, joinChunk_8, joinChunk_9, joinChunk_10, joinChunk_11, joinChunk_12, joinChunk_13, joinChunk_14, joinChunk_15, joinChunk_16, joinChunk_17, joinChunk_18, joinChunk_19, joinChunk_20, joinChunk_21, joinChunk_22, joinChunk_23, joinChunk_24, joinChunk_25, joinChunk_26, joinChunk_27, joinChunk_28, joinChunk_29, joinChunk_30, joinChunk_31, joinChunk_32, joinChunk_33, joinChunk_34, joinChunk_35, joinChunk_36, joinChunk_37, joinChunk_38, joinChunk_39, joinChunk_40, joinChunk_41, joinChunk_42, joinChunk_43, joinChunk_44, joinChunk_45, joinChunk_46, joinChunk_47, joinChunk_48, joinChunk_49, joinChunk_50, joinChunk_51, joinChunk_52, joinChunk_53, joinChunk_54, joinChunk_55, joinChunk_56, joinChunk_57, joinChunk_58, joinChunk_59, joinChunk_60, joinChunk_61, joinChunk_62, joinChunk_63, joinChunk_64, joinChunk_65, joinChunk_66, joinChunk_67, joinChunk_68, joinChunk_69, joinChunk_70, joinChunk_71, joinChunk_72, joinChunk_73, joinChunk_74, joinChunk_75, joinChunk_76, joinChunk_77, joinChunk_78, joinChunk_79, joinChunk_80, joinChunk_81, joinChunk_82, joinChunk_83, joinChunk_84, joinChunk_85, joinChunk_86, joinChunk_87, joinChunk_88, joinChunk_89, joinChunk_90, joinChunk_91, joinChunk_92, joinChunk_93, joinChunk_94, joinChunk_95, joinChunk_96, joinChunk_97, joinChunk_98, joinChunk_99, joinChunk_100, joinChunk_101, joinChunk_102, joinChunk_103, joinChunk_104, joinChunk_105, joinChunk_106, joinChunk_107, joinChunk_108, joinChunk_109, joinChunk_110, joinChunk_111, joinChunk_112, joinChunk_113, joinChunk_114, joinChunk_115, joinChunk_116, joinChunk_117, joinChunk_118, joinChunk_119, joinChunk_120]

theorem finChunk_all (k : ℕ) (hk : k < 60) : finChunk k = true := by
  interval_cases k
  exacts [finChunk_0, finChunk_1, finChunk_2, finChunk_3, finChunk_4, finChunk_5, finChunk_6, finChunk_7, finChunk_8, finChunk_9, finChunk_10, finChunk_11, finChunk_12, finChunk_13, finChunk_14, finChunk_15, finChunk_16, finChunk_17, finChunk_18, finChunk_19, finChunk_20, finChunk_21, finChunk_22, finChunk_23, finChunk_24, finChunk_25, finChunk_26, finChunk_27, finChunk_28, finChunk_29, finChunk_30, finChunk_31, finChunk_32, finChunk_33, finChunk_34, finChunk_35, finChunk_36, finChunk_37, finChunk_38, finChunk_39, finChunk_40, finChunk_41, finChunk_42, finChunk_43, finChunk_44, finChunk_45, finChunk_46, finChunk_47, finChunk_48, finChunk_49, finChunk_50, finChunk_51, finChunk_52, finChunk_53, finChunk_54, finChunk_55, finChunk_56, finChunk_57, finChunk_58, finChunk_59]

theorem join_adm (p q : ℕ × ℕ) (hp : p ∈ LOS) (hq : q ∈ LES)
    (hpair : pairB p.1 p.2 q.1 q.2 = true) : (p.1, p.2, q.1, q.2) ∈ AdmS := by
  obtain ⟨k, hk, hm⟩ := chunk_cover LOS 10 (by norm_num) p hp
  have hc := joinChunk_all k (by have := LOS_len; omega)
  unfold joinChunk at hc
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp hc) p hm)) q hq
  simpa [hpair] using h

theorem fin_none (X Y : ℕ × ℕ × ℕ × ℕ) (hX : X ∈ AdmS) (hY : Y ∈ AdmS)
    (hs : X.2.1 + X.2.2.2 + (Y.2.1 + Y.2.2.2) = 34) : jointB X Y = false := by
  obtain ⟨k, hk, hm⟩ := chunk_cover AdmS 7 (by norm_num) X hX
  have hc := finChunk_all k (by have := AdmS_len; omega)
  unfold finChunk at hc
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp hc) X hm)) Y hY
  simpa [hs] using h

theorem charsB_wf : charsB.all (fun c => decide (c.2.1 < 16) && (c.1 || c.2.1 != 0)) = true := by
  decide +kernel

theorem tabB : ∀ w : Fin 16, w ≠ 0 →
    (cA 0 33047 false w.val = 2 ∨ cA 0 33047 false w.val = 4) ∧
    cA 0 33047 false w.val + cA 0 33047 true w.val = 6 := by decide +kernel

theorem ones_zero (T : Finset (Word 4)) : ones (maskOf T) 0 = 0 := by
  have h := ones_maskOf T 0
  rw [cube4_zero, cnt1_zero] at h
  exact h


theorem admB (S : Finset (Word 5)) (hodd : S.card % 2 = 1)
    (hS : ∀ (al : Bool) (w : Fin 16), (al = true ∨ w ≠ 0) →
      cA (maskOf (sl S 0)) (maskOf (sl S 1)) al w.val % 2 = 0 ∧
      S.card + 3 ≤ 2 * cA (maskOf (sl S 0)) (maskOf (sl S 1)) al w.val +
        2 * cA 0 33047 al w.val ∧
      2 * cA (maskOf (sl S 0)) (maskOf (sl S 1)) al w.val + 3 ≤
        S.card + 2 * cA 0 33047 al w.val) :
    (maskOf (sl S 0), cnt (maskOf (sl S 0)), maskOf (sl S 1), cnt (maskOf (sl S 1))) ∈ AdmS := by
  have hn := card_sl_add S
  have c0 := cnt_maskOf (sl S 0)
  have c1 := cnt_maskOf (sl S 1)
  have hn1 : (sl S 1).card % 2 = 0 := by
    have h := (hS true 0 (Or.inl rfl)).1
    have e : cA (maskOf (sl S 0)) (maskOf (sl S 1)) true (0 : Fin 16).val =
        ones (maskOf (sl S 0)) 0 + (cnt (maskOf (sl S 1)) - ones (maskOf (sl S 1)) 0) := rfl
    rw [e, ones_zero, ones_zero] at h
    omega
  have per : ∀ i, i < 15 →
      (S.card % 4 = 1 →
        (cnt (maskOf (sl S 0)) + 1 = 2 * ones (maskOf (sl S 0)) (i + 1) ∨
          cnt (maskOf (sl S 0)) = 2 * ones (maskOf (sl S 0)) (i + 1) + 1) ∨
          cnt (maskOf (sl S 0)) = 2 * ones (maskOf (sl S 0)) (i + 1) + 3) ∧
      (S.card % 4 = 3 →
        (cnt (maskOf (sl S 0)) + 3 = 2 * ones (maskOf (sl S 0)) (i + 1) ∨
          cnt (maskOf (sl S 0)) + 1 = 2 * ones (maskOf (sl S 0)) (i + 1)) ∨
          cnt (maskOf (sl S 0)) = 2 * ones (maskOf (sl S 0)) (i + 1) + 1) ∧
      ((cnt (maskOf (sl S 1)) + 2 = 2 * ones (maskOf (sl S 1)) (i + 1) ∨
          cnt (maskOf (sl S 1)) = 2 * ones (maskOf (sl S 1)) (i + 1)) ∨
          cnt (maskOf (sl S 1)) = 2 * ones (maskOf (sl S 1)) (i + 1) + 2) := by
    intro i hi
    obtain ⟨w, hw⟩ : ∃ w : Fin 16, w.val = i + 1 := ⟨⟨i + 1, by omega⟩, rfl⟩
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0] at hw
      exact absurd hw (by simp)
    obtain ⟨f1, f2, f3⟩ := hS false w (Or.inr hw0)
    obtain ⟨t1, t2, t3⟩ := hS true w (Or.inr hw0)
    obtain ⟨hh, h6⟩ := tabB w hw0
    have eF : cA (maskOf (sl S 0)) (maskOf (sl S 1)) false w.val =
        ones (maskOf (sl S 0)) w.val + ones (maskOf (sl S 1)) w.val := rfl
    have eT : cA (maskOf (sl S 0)) (maskOf (sl S 1)) true w.val =
        ones (maskOf (sl S 0)) w.val +
          (cnt (maskOf (sl S 1)) - ones (maskOf (sl S 1)) w.val) := rfl
    have o1 := ones_maskOf (sl S 1) w
    have o2 := cntv_one (sl S 1) (cube4 w)
    rw [hw] at eF eT f1 f2 f3 t1 t2 t3 hh h6 o1
    refine ⟨fun m1 => ?_, fun m3 => ?_, ?_⟩ <;> rcases hh with hh | hh <;> omega
  have hO : condO (maskOf (sl S 0)) = true := by
    unfold condO
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨by omega, ?_⟩
    rcases (by omega : S.card % 4 = 1 ∨ S.card % 4 = 3) with m1 | m3
    · left
      intro i hi
      have := (per i hi).1 m1
      unfold okP
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact this
    · right
      intro i hi
      have := (per i hi).2.1 m3
      unfold okM
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact this
  have hE : condE (maskOf (sl S 1)) = true := by
    unfold condE
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨by omega, ?_⟩
    intro i hi
    have := (per i hi).2.2
    unfold okE
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact this
  have mO : (maskOf (sl S 0), cnt (maskOf (sl S 0))) ∈ LOS := by
    have h := chkO_all (maskOf (sl S 0)) (maskOf_lt _)
    unfold chkO at h
    rw [hO] at h
    simpa using h
  have mE : (maskOf (sl S 1), cnt (maskOf (sl S 1))) ∈ LES := by
    have h := chkE_all (maskOf (sl S 1)) (maskOf_lt _)
    unfold chkE at h
    rw [hE] at h
    simpa using h
  have hp : pairB (maskOf (sl S 0)) (cnt (maskOf (sl S 0))) (maskOf (sl S 1))
      (cnt (maskOf (sl S 1))) = true := by
    unfold pairB
    rw [Bool.and_eq_true]
    refine ⟨by rw [beq_iff_eq]; omega, ?_⟩
    rw [List.all_eq_true]
    intro c hc
    have hwf := charsB_wf
    rw [List.all_eq_true] at hwf
    have h1 := hwf c hc
    have hok := charsB_ok
    rw [List.all_eq_true] at hok
    have h2 := beq_iff_eq.mp (hok c hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at h1
    obtain ⟨hlt, hnz⟩ := h1
    have hnz' : c.1 = true ∨ (⟨c.2.1, hlt⟩ : Fin 16) ≠ 0 := by
      rcases hnz with h | h
      · exact Or.inl h
      · exact Or.inr (fun h0 => h (congrArg Fin.val h0))
    obtain ⟨g1, g2, g3⟩ := hS c.1 ⟨c.2.1, hlt⟩ hnz'
    change cA _ _ c.1 c.2.1 % 2 = 0 at g1
    change S.card + 3 ≤ 2 * cA _ _ c.1 c.2.1 + 2 * cA 0 33047 c.1 c.2.1 at g2
    change 2 * cA _ _ c.1 c.2.1 + 3 ≤ S.card + 2 * cA 0 33047 c.1 c.2.1 at g3
    rw [h2] at g2 g3
    unfold cA at g1 g2 g3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  exact join_adm _ _ mO mE hp


theorem coreB_false (A B : Finset (Word 5)) (h : CoreB Fω A B)
    (hev : ∀ z, cnt1 A z % 2 = 0) : False := by
  obtain ⟨h34, hodd, hz⟩ := h
  have facts : ∀ (al : Bool) (w : Fin 16), (al = true ∨ w ≠ 0) →
      ∃ x y hh : ℕ, x = cA (maskOf (sl A 0)) (maskOf (sl A 1)) al w.val ∧
        y = cA (maskOf (sl B 0)) (maskOf (sl B 1)) al w.val ∧
        hh = cA 0 33047 al w.val ∧ x ≤ A.card ∧ y ≤ B.card ∧ x % 2 = 0 ∧ y % 2 = 0 ∧
        18 ≤ hh + x + y ∧ x + y ≤ hh + 16 ∧ 19 + y ≤ hh + x + B.card ∧
        x + B.card ≤ 15 + hh + y := by
    intro al w hne
    have hz0 := cons_ne_zero5 al w hne
    have p := hz _ hz0 0
    have q := hz _ hz0 1
    rw [zero_add, cntv_zero, cntv_zero] at p
    rw [one_add_one_F, cntv_zero] at q
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨q1, q2, q3⟩ := q
    have a1 := cntv_one A (Fin.cons (toF al) (cube4 w) : Word 5)
    have b1 := cntv_one B (Fin.cons (toF al) (cube4 w) : Word 5)
    have ev := hev (Fin.cons (toF al) (cube4 w) : Word 5)
    exact ⟨_, _, _, cnt1_blk A al w, cnt1_blk B al w, cnt1_Fω_blk al w, by omega, by omega,
      ev, by omega, by omega, by omega, by omega, by omega⟩
  have hXA := admB A hodd (by
    intro al w hne
    obtain ⟨x, y, hh, ex, ey, eh, _, _, _, _, _, _, _, _⟩ := facts al w hne
    rw [← ex, ← eh]
    refine ⟨by omega, by omega, by omega⟩)
  have hXB := admB B (by omega) (by
    intro al w hne
    obtain ⟨x, y, hh, ex, ey, eh, _, _, _, _, _, _, _, _⟩ := facts al w hne
    rw [← ey, ← eh]
    refine ⟨by omega, by omega, by omega⟩)
  have nA := card_sl_add A
  have nB := card_sl_add B
  have cA0 := cnt_maskOf (sl A 0)
  have cA1 := cnt_maskOf (sl A 1)
  have cB0 := cnt_maskOf (sl B 0)
  have cB1 := cnt_maskOf (sl B 1)
  have hf := fin_none _ _ hXA hXB (by
    show cnt (maskOf (sl A 0)) + cnt (maskOf (sl A 1)) +
      (cnt (maskOf (sl B 0)) + cnt (maskOf (sl B 1))) = 34
    omega)
  have ht : jointB (maskOf (sl A 0), cnt (maskOf (sl A 0)), maskOf (sl A 1), cnt (maskOf (sl A 1)))
      (maskOf (sl B 0), cnt (maskOf (sl B 0)), maskOf (sl B 1), cnt (maskOf (sl B 1))) = true := by
    unfold jointB
    rw [List.all_eq_true]
    intro c hc
    have hwf := charsB_wf
    rw [List.all_eq_true] at hwf
    have h1 := hwf c hc
    have hok := charsB_ok
    rw [List.all_eq_true] at hok
    have h2 := beq_iff_eq.mp (hok c hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at h1
    obtain ⟨hlt, hnz⟩ := h1
    have hnz' : c.1 = true ∨ (⟨c.2.1, hlt⟩ : Fin 16) ≠ 0 := by
      rcases hnz with h | h
      · exact Or.inl h
      · exact Or.inr (fun h0 => h (congrArg Fin.val h0))
    obtain ⟨x, y, hh, ex, ey, eh, _, _, _, _, j1, j2, j3, j4⟩ := facts c.1 ⟨c.2.1, hlt⟩ hnz'
    change x = cA _ _ c.1 c.2.1 at ex
    change y = cA _ _ c.1 c.2.1 at ey
    change hh = cA 0 33047 c.1 c.2.1 at eh
    rw [h2] at eh
    unfold cA at ex ey
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [ht] at hf
  exact absurd hf (by decide)


theorem typeB_false (L A B : Finset (Word 5)) (hc : L.card = 6)
    (h2 : ∀ y, y ≠ 0 → 2 ≤ cnt1 L y) (hev : ∀ y, cnt1 L y % 2 = 0)
    (h : CoreB L A B) : False := by
  obtain ⟨g, hg⟩ := frame6 L hc h2 hev
  have h' := CoreB_image h g
  rw [hg] at h'
  obtain ⟨A', B', hn, he⟩ := coreB_norm h'
  exact coreB_false A' B' hn he


theorem typeA_false (L5 A B : Finset (Word 5)) (hc : L5.card = 5)
    (h1 : ∀ y, y ≠ 0 → 1 ≤ cnt1 L5 y) (h : CoreA L5 A B) : False := by
  obtain ⟨g, hg⟩ := frame5 L5 hc h1
  have h' := CoreA_image h g
  rw [hg] at h'
  exact coreA_false _ _ h'

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.typeB_false
#print axioms Binary73.Heavy71C.typeA_false

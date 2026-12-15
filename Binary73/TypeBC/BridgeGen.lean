import Binary73.TypeBC.Core
import Binary73.TypeBC.Replay











namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

variable {C : BinaryCode 73} {U : Submodule F C}




def enc4 (y : Fin 4 → C) (u : Nat) : C := ∑ i : Fin 4, if u.testBit i.val then y i else 0


def pack4 (b : Fin 4 → F) : Nat := ∑ i : Fin 4, (b i).val * 2^i.val


def lab4 (y : Fin 4 → C) (j : Fin 73) : Nat := pack4 (fun i => (y i).val j)

theorem pack4_lt : ∀ b : Fin 4 → F, pack4 b < 16 := by decide +kernel

theorem pack4_zero : ∀ b : Fin 4 → F, pack4 b = 0 ↔ ∀ i, b i = 0 := by decide +kernel

theorem sel_dot : ∀ (b : Fin 4 → F) (u : Fin 16),
    (∑ i : Fin 4, if u.val.testBit i.val then b i else 0) = ((dotp (pack4 b) u.val : Nat) : F) := by
  decide +kernel

theorem enc4_val (y : Fin 4 → C) (u : Nat) (hu : u < 16) (j : Fin 73) :
    (enc4 y u).val j = ((dotp (lab4 y j) u : Nat) : F) := by
  have h : (∑ i : Fin 4, if u.testBit i.val then (y i).val j else 0) =
      ((dotp (pack4 (fun i => (y i).val j)) u : Nat) : F) := sel_dot (fun i => (y i).val j) ⟨u, hu⟩
  unfold enc4 lab4
  rw [← h, Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem add_self (x : C) : x + x = 0 := by
  ext j; exact (by decide : ∀ t : F, t + t = 0) _

theorem enc4_xor (y : Fin 4 → C) (u v : Nat) :
    enc4 y (u ^^^ v) = enc4 y u + enc4 y v := by
  unfold enc4
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases u.testBit i.val <;> cases v.testBit i.val <;> simp [add_self]

theorem enc4_mem (y : Fin 4 → C) (h : ∀ i, y i ∈ U) (u : Nat) : enc4 y u ∈ U := by
  unfold enc4
  apply Submodule.sum_mem
  intro i _
  split
  · exact h i
  · exact U.zero_mem

theorem natF_ne_zero (n : Nat) : ((n : Nat) : F) ≠ 0 ↔ n % 2 = 1 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; omega

theorem dotp_zero_left (u : Nat) : dotp 0 u = 0 := by simp [dotp, par4]

theorem xor_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases a.testBit i <;> cases b.testBit i <;> simp
  · rintro rfl; exact Nat.xor_self a



theorem len_filter_range (f : Nat → Bool) : ∀ n,
    ((List.range n).filter f).length = ((Finset.range n).filter (fun q => f q = true)).card
  | 0 => rfl
  | n+1 => by
    rw [List.range_succ, List.filter_append, List.length_append, len_filter_range f n,
      Finset.range_add_one, Finset.filter_insert]
    by_cases h : f n = true
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [List.filter, h]
    · rw [if_neg h]
      simp [List.filter, h]

theorem count16_eq (f : Nat → Bool) :
    count16 f = ((Finset.range 16).filter (fun q => f q = true)).card :=
  len_filter_range f 16

theorem count16_congr (f g : Nat → Bool) (h : ∀ q < 16, f q = g q) : count16 f = count16 g := by
  unfold count16
  rw [List.filter_congr (fun x hx => h x (List.mem_range.mp hx))]

theorem lams_sum (g : Nat → Nat) : (lams.map g).sum = ∑ i ∈ Finset.range 15, g i := by
  simp [lams, Finset.sum_range_succ, List.range_succ, add_assoc]

theorem getD_range16 : ∀ q < 16, (List.range 16).getD q 0 = q := by decide


theorem fiber_count (lam pz : Fin 73 → Nat)
    (inj : ∀ i j, lam i = lam j → pz i = pz j → i = j) (hp : ∀ j, pz j < 16)
    (l : Nat) (h : Nat → Bool) :
    (Finset.univ.filter (fun j => lam j = l ∧ h (pz j) = true)).card =
      count16 (fun q => decide (∃ j, lam j = l ∧ pz j = q) && h q) := by
  rw [count16_eq]
  have img : (Finset.univ.filter (fun j => lam j = l ∧ h (pz j) = true)).image pz =
      (Finset.range 16).filter
        (fun q => (decide (∃ j, lam j = l ∧ pz j = q) && h q) = true) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨hl, hh⟩, rfl⟩
      exact ⟨hp j, ⟨j, hl, rfl⟩, hh⟩
    · rintro ⟨_, ⟨j, hl, rfl⟩, hh⟩
      exact ⟨j, ⟨hl, hh⟩, rfl⟩
  rw [← img, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
  exact inj a b (ha.1.trans hb.1.symm) hab




structure UF (C : BinaryCode 73) (U : Submodule F C) where
  yU : Fin 4 → C
  inU : ∀ i, yU i ∈ U
  indepU : ∀ u < 16, enc4 yU u = 0 → u = 0


structure Frame (C : BinaryCode 73) (U : Submodule F C) extends UF C U where
  yQ : Fin 4 → C
  indep : ∀ u < 16, ∀ z < 16, enc4 yU u + enc4 yQ z = 0 → u = 0 ∧ z = 0


structure Std (C : BinaryCode 73) (U : Submodule F C) (K : Case) extends Frame C U where
  wq : ∀ u < 16, ∀ z < 16, wt (enc4 yU u + enc4 yQ z).val % 4 = 2 * K.q u z
  ePos : 0 < K.e
  eLt : K.e < 16
  outerE : ∀ j, j ∉ Intrinsic.support U → (enc4 yQ K.e).val j = 1
  mU : ∀ l, 0 < l → l < 16 → (Finset.univ.filter fun j => lab4 yU j = l).card = K.m l

theorem eight_e : ∀ e < 16, 0 < e →
    ((Finset.range 16).filter (fun q => dotp q e = 1)).card = 8 := by decide

theorem lift_ne : ∀ l < 16, 0 < l → ∃ u < 16, dotp l u = 1 := by decide

theorem enc4_zero (y : Fin 4 → C) : enc4 y 0 = 0 := by simp [enc4]

theorem dimU (p : ParentCore C U) : Module.finrank F U = 4 := by
  obtain ⟨V, _, h3, hr, _⟩ := p.flag
  subst h3; exact hr 3

section
variable (g : UF C U)

theorem spanU (p : ParentCore C U) (x : C) (hx : x ∈ U) : ∃ u < 16, x = enc4 g.yU u := by
  let f : Fin 16 → U := fun u => ⟨enc4 g.yU u.val, enc4_mem g.yU g.inU u.val⟩
  have inj : Function.Injective f := by
    intro u u' h
    have h1 : enc4 g.yU u.val = enc4 g.yU u'.val := congrArg Subtype.val h
    have h0 : enc4 g.yU (u.val ^^^ u'.val) = 0 := by
      rw [enc4_xor, h1, add_self]
    have hu : u.val ^^^ u'.val < 16 := Nat.xor_lt_two_pow (n := 4) u.isLt u'.isLt
    have := g.indepU _ hu h0
    rw [xor_zero_iff] at this
    exact Fin.ext this
  have card : Fintype.card U = 16 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := U), dimU p, ZMod.card]; rfl
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by rw [card]; simp⟩
  obtain ⟨u, hu⟩ := bij.2 ⟨x, hx⟩
  exact ⟨u.val, u.isLt, (congrArg Subtype.val hu).symm⟩

theorem not_supp_iff (p : ParentCore C U) (j : Fin 73) :
    j ∉ Intrinsic.support U ↔ lab4 g.yU j = 0 := by
  constructor
  · intro h
    unfold lab4
    rw [pack4_zero]
    intro i
    by_contra ne
    apply h
    simp only [Intrinsic.support, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨g.yU i, g.inU i⟩, ne⟩
  · intro h0 hj
    simp only [Intrinsic.support, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨x, hx⟩, hne⟩ := hj
    obtain ⟨u, hu, rfl⟩ := spanU g p x hx
    apply hne
    change (enc4 g.yU u).val j = 0
    rw [enc4_val _ _ hu, h0, dotp_zero_left]; rfl

end

section
variable (f : Frame C U)


def word (u z : Nat) : C := enc4 f.yU u + enc4 f.yQ z

theorem word_val (u z : Nat) (hu : u < 16) (hz : z < 16) (j : Fin 73) :
    (word f u z).val j = ((dotp (lab4 f.yU j) u + dotp (lab4 f.yQ j) z : Nat) : F) := by
  unfold word
  rw [Submodule.coe_add, Pi.add_apply, enc4_val _ _ hu, enc4_val _ _ hz, Nat.cast_add]

theorem word_inj : Function.Injective (fun x : Fin 16 × Fin 16 => word f x.1.val x.2.val) := by
  rintro ⟨u, z⟩ ⟨u', z'⟩ h
  simp only [word] at h
  have h0 : enc4 f.yU (u.val ^^^ u'.val) + enc4 f.yQ (z.val ^^^ z'.val) = 0 := by
    rw [enc4_xor, enc4_xor]
    have : enc4 f.yU u.val + enc4 f.yU u'.val + (enc4 f.yQ z.val + enc4 f.yQ z'.val) =
        (enc4 f.yU u.val + enc4 f.yQ z.val) + (enc4 f.yU u'.val + enc4 f.yQ z'.val) := by abel
    rw [this, h, add_self]
  have hu : u.val ^^^ u'.val < 16 := Nat.xor_lt_two_pow (n := 4) u.isLt u'.isLt
  have hz : z.val ^^^ z'.val < 16 := Nat.xor_lt_two_pow (n := 4) z.isLt z'.isLt
  obtain ⟨a, b⟩ := f.indep _ hu _ hz h0
  rw [xor_zero_iff] at a b
  exact Prod.ext (Fin.ext a) (Fin.ext b)

theorem word_surj (p : ParentCore C U) (x : C) : ∃ u < 16, ∃ z < 16, x = word f u z := by
  have bij : Function.Bijective (fun x : Fin 16 × Fin 16 => word f x.1.val x.2.val) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨word_inj f, by rw [cardC p]; simp⟩
  obtain ⟨⟨u, z⟩, h⟩ := bij.2 x
  exact ⟨u.val, u.isLt, z.val, z.isLt, h.symm⟩

theorem lab_inj (p : ParentCore C U) (proj : Projective C) (i j : Fin 73)
    (hl : lab4 f.yU i = lab4 f.yU j) (hp : lab4 f.yQ i = lab4 f.yQ j) : i = j := by
  apply proj.2
  ext x
  obtain ⟨u, hu, z, hz, rfl⟩ := word_surj f p x
  change (word f u z).val i = (word f u z).val j
  rw [word_val f u z hu hz, word_val f u z hu hz, hl, hp]

end

section
variable {K : Case} (s : Std C U K)



theorem outer_dot (p : ParentCore C U) (j : Fin 73) (h0 : lab4 s.yU j = 0) :
    dotp (lab4 s.yQ j) K.e = 1 := by
  have h := s.outerE j ((not_supp_iff s.toFrame.toUF p j).mpr h0)
  rw [enc4_val _ _ s.eLt] at h
  have lt := dotp_lt (lab4 s.yQ j) K.e
  by_contra ne
  have z : dotp (lab4 s.yQ j) K.e = 0 := by omega
  rw [z] at h; exact absurd h (by decide)

theorem outer_set (p : ParentCore C U) (proj : Projective C) :
    ∀ q < 16, decide (∃ j, lab4 s.yU j = 0 ∧ lab4 s.yQ j = q) = (dotp q K.e == 1) := by
  let A := (Finset.range 16).filter (fun q => ∃ j, lab4 s.yU j = 0 ∧ lab4 s.yQ j = q)
  let B := (Finset.range 16).filter (fun q => dotp q K.e = 1)
  have sub : A ⊆ B := by
    intro q hq
    simp only [A, B, Finset.mem_filter, Finset.mem_range] at hq ⊢
    obtain ⟨hq16, j, h0, rfl⟩ := hq
    exact ⟨hq16, outer_dot s p j h0⟩
  have cardA : A.card = 8 := by
    have e1 : A = (Finset.univ.filter (fun j => lab4 s.yU j = 0)).image (lab4 s.yQ) := by
      ext q
      simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨_, j, h0, rfl⟩; exact ⟨j, h0, rfl⟩
      · rintro ⟨j, h0, rfl⟩; exact ⟨pack4_lt _, j, h0, rfl⟩
    rw [e1, Finset.card_image_of_injOn]
    · have e2 : Finset.univ.filter (fun j => lab4 s.yU j = 0) = (Intrinsic.support U)ᶜ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        exact (not_supp_iff s.toFrame.toUF p j).symm
      rw [e2, support_size p]
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      exact lab_inj s.toFrame p proj a b (ha.trans hb.symm) hab
  have cardB : B.card = 8 := eight_e _ s.eLt s.ePos
  have eq : A = B := Finset.eq_of_subset_of_card_le sub (by rw [cardA, cardB])
  intro q hq
  have h := congrArg (fun S => q ∈ S) eq
  simp only [A, B, Finset.mem_filter, Finset.mem_range, eq_iff_iff] at h
  have h' := (and_congr_right_iff.mp h) hq
  by_cases hd : dotp q K.e = 1
  · simp [hd, h'.mpr hd]
  · simp [hd, mt h'.mp hd]




def colP (l : Nat) : Nat :=
  Replay.maskOf (fun q => decide (∃ j, lab4 s.yU j = l ∧ lab4 s.yQ j = q)) (List.range 16)

theorem colP_bit (l q : Nat) (hq : q < 16) :
    (colP s l).testBit q = decide (∃ j, lab4 s.yU j = l ∧ lab4 s.yQ j = q) := by
  unfold colP
  rw [Replay.testBit_maskOf _ _ _ (by simpa using hq), getD_range16 q hq]

theorem wt_word (u z : Nat) (hu : u < 16) (hz : z < 16) :
    wt (word s.toFrame u z).val =
      (Finset.univ.filter (fun j => (dotp (lab4 s.yU j) u + dotp (lab4 s.yQ j) z) % 2 = 1)).card := by
  change hammingNorm _ = _
  unfold hammingNorm
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [word_val s.toFrame u z hu hz, natF_ne_zero]

theorem weight_eq (p : ParentCore C U) (proj : Projective C) (u z : Nat) (hu : u < 16) (hz : z < 16) :
    weight K (colP s) u z = wt (word s.toFrame u z).val := by
  rw [wt_word s u z hu hz]
  have inj := lab_inj s.toFrame p proj
  have hp : ∀ j, lab4 s.yQ j < 16 := fun j => pack4_lt _

  rw [Finset.card_eq_sum_card_fiberwise (f := lab4 s.yU) (t := Finset.range 16)
    (fun j _ => Finset.mem_range.mpr (pack4_lt _))]
  have fib : ∀ l ∈ Finset.range 16,
      ((Finset.univ.filter (fun j => (dotp (lab4 s.yU j) u + dotp (lab4 s.yQ j) z) % 2 = 1)).filter
        (fun j => lab4 s.yU j = l)).card =
      count16 (fun q => decide (∃ j, lab4 s.yU j = l ∧ lab4 s.yQ j = q) &&
        ((dotp l u + dotp q z) % 2 == 1)) := by
    intro l _
    rw [← fiber_count _ _ inj hp l (fun q => (dotp l u + dotp q z) % 2 == 1)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩; exact ⟨h1, rfl⟩
  rewrite [Finset.sum_congr rfl fib, Finset.sum_range_succ', weight, lams_sum, add_comm (outer K.e z)]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    unfold cnt
    apply count16_congr
    intro q hq
    rw [colP_bit s _ q hq]
  · apply count16_congr
    intro q hq
    rw [outer_set s p proj q hq, dotp_zero_left, zero_add, Nat.mod_eq_of_lt (dotp_lt q z)]



theorem valid_of_std (p : ParentCore C U) (proj : Projective C)
    (hub : ∀ x : C, wt x.val ≤ K.ub) : Valid K (colP s) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    unfold card
    rw [← s.mU (i+1) (by omega) (by omega)]
    have hf := fiber_count _ _ (lab_inj s.toFrame p proj) (fun j => pack4_lt _) (i+1) (fun _ => true)
    simp only [and_true, Bool.and_true] at hf
    rw [hf]
    apply count16_congr
    intro q hq
    rw [colP_bit s _ q hq]
  · intro u hu z hz nz
    rw [weight_eq s p proj u z hu hz]
    refine ⟨?_, hub _, ?_⟩
    · apply p.distance _ (word s.toFrame u z).property
      intro h0
      have h1 : word s.toFrame u z = 0 := Subtype.ext (by simpa using h0)
      exact nz (s.indep u hu z hz h1)
    · exact s.wq u hu z hz

end
end
end Binary73.TypeBC.Bridge

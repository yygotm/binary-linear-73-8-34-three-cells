import Binary73.TypeBC.BridgeAlg
import Binary73.Chart50
import Binary73.TypeBC.BridgeFin1C









namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

variable {C : BinaryCode 73} {U : Submodule F C}


def TypeC (U : Submodule F C) : Prop := Intrinsic.subCount U 34 = 10 ∧ Intrinsic.subCount U 36 = 5

def TypeB (U : Submodule F C) : Prop :=
  Intrinsic.subCount U 34 = 11 ∧ Intrinsic.subCount U 36 = 3 ∧ Intrinsic.subCount U 38 = 1

theorem zero_of_bits : ∀ u < 16, (∀ i : Fin 4, u.testBit i.val = false) → u = 0 := by decide


theorem basis4 {W : Submodule F C} (h : Module.finrank F W = 4) :
    ∃ y : Fin 4 → C, (∀ i, y i ∈ W) ∧ ∀ u < 16, enc4 y u = 0 → u = 0 := by
  letI : AddCommGroup W := Submodule.addCommGroup (R := F) (M := C) W
  haveI : Nontrivial ↥W := Module.nontrivial_of_finrank_pos (R := F) (M := ↥W) (by rw [h]; decide)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  obtain ⟨a, _⟩ := Leaf50.uChart v hv h
  refine ⟨fun i => ((a (Pi.single i 1) : W) : C), fun i => (a _).property, ?_⟩
  intro u hu he
  let x : Word 4 := fun k => if u.testBit k.val then 1 else 0
  have key : enc4 (fun i => ((a (Pi.single i 1) : W) : C)) u = ((a x : W) : C) := by
    conv_rhs => rw [← BinaryD26.word_eq_sum_single x]
    rw [map_sum, Submodule.coe_sum]
    unfold enc4
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Submodule.coe_smul]
    simp only [x]
    split <;> simp
  rw [key] at he
  have h0 : a x = 0 := Subtype.ext he
  have hw : x = 0 := a.injective (h0.trans (map_zero a).symm)
  apply zero_of_bits u hu
  intro i
  have := congrFun hw i
  simp only [x, Pi.zero_apply] at this
  by_contra hb
  simp [hb] at this

theorem uf_exists (p : ParentCore C U) : Nonempty (UF C U) := by
  obtain ⟨y, hy, hi⟩ := basis4 (dimU p)
  exact ⟨⟨y, hy, hi⟩⟩

theorem enc4_inj (g : UF C U) (a b : Nat) (ha : a < 16) (hb : b < 16)
    (h : enc4 g.yU a = enc4 g.yU b) : a = b := by
  have h0 : enc4 g.yU (a ^^^ b) = 0 := by rw [enc4_xor, h, add_self]
  have := g.indepU _ (Nat.xor_lt_two_pow (n := 4) ha hb) h0
  rwa [xor_zero_iff] at this


theorem subCount_eq (p : ParentCore C U) (g : UF C U) (t : Nat) :
    Intrinsic.subCount U t = ((Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = t)).card := by
  unfold Intrinsic.subCount
  symm
  apply Finset.card_bij (fun u _ => (⟨enc4 g.yU u, enc4_mem g.yU g.inU u⟩ : U))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact enc4_inj g a b ha.1 hb.1 (congrArg Subtype.val h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨u, hu, hxu⟩ := spanU g p x.val x.property
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      rw [← hxu]; exact ⟨hu, hx⟩
    · exact Subtype.ext hxu.symm

theorem wt_enc4_zero (y : Fin 4 → C) : wt (enc4 y 0).val = 0 := by
  rw [enc4_zero]; simp [wt]


theorem typeC_vals (p : ParentCore C U) (g : UF C U) (hC : TypeC U) (u : Nat) (h0 : 0 < u)
    (h16 : u < 16) : wt (enc4 g.yU u).val = 34 ∨ wt (enc4 g.yU u).val = 36 := by
  have c34 := (subCount_eq p g 34).symm.trans hC.1
  have c36 := (subCount_eq p g 36).symm.trans hC.2
  let A := (Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = 34)
  let B := (Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = 36)
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [A, B, Finset.mem_filter] at hx hx'
    omega
  have sub : A ∪ B ⊆ (Finset.range 16).erase 0 := by
    intro x hx
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨fun e => ?_, h1⟩; subst e; rw [wt_enc4_zero] at h2; omega
    · refine ⟨fun e => ?_, h1⟩; subst e; rw [wt_enc4_zero] at h2; omega
  have card : (A ∪ B).card = ((Finset.range 16).erase 0).card := by
    rw [Finset.card_union_of_disjoint dis]
    simp only [A, B] at c34 c36 ⊢
    rw [c34, c36]; simp
  have eq := Finset.eq_of_subset_of_card_le sub card.ge
  have hu : u ∈ (Finset.range 16).erase 0 := by simp; omega
  rw [← eq] at hu
  simp only [A, B, Finset.mem_union, Finset.mem_filter] at hu
  rcases hu with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem maskOf_lt (f : Nat → Bool) : ∀ L : List Nat, Replay.maskOf f L < 2 ^ L.length
  | [] => by simp [Replay.maskOf]
  | x :: L => by
    have := maskOf_lt f L
    simp only [Replay.maskOf, List.length_cons, pow_succ]
    generalize 2 ^ L.length = N at *
    split <;> omega

theorem mask_bit (f : Nat → Bool) (q : Nat) (hq : q < 16) :
    (Replay.maskOf f (List.range 16)).testBit q = f q := by
  rw [Replay.testBit_maskOf _ _ _ (by simpa using hq), getD_range16 q hq]

theorem mask_lt (f : Nat → Bool) : Replay.maskOf f (List.range 16) < 65536 := by
  have := maskOf_lt f (List.range 16); simpa using this


theorem count16_filter (P : Nat → Prop) [DecidablePred P] :
    count16 (fun u => decide (P u)) = ((Finset.range 16).filter P).card := by
  rw [count16_eq]; simp

theorem sum_dot_t (l : Nat) (P : Nat → Prop) [DecidablePred P] :
    ∑ u ∈ Finset.range 16, dotp l u * (if P u then 1 else 0) =
      ((Finset.range 16).filter (fun u => P u ∧ dotp l u = 1)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro u _
  have := dotp_lt l u
  by_cases hp : P u <;> by_cases hd : dotp l u = 1 <;> simp [hp, hd] <;> omega

theorem getD_lt16 : ∀ (L : List Nat), (∀ x ∈ L, x < 16) → ∀ k, L.getD k 0 < 16
  | [], _, k => by simp
  | x :: L, h, 0 => by simpa using h x (by simp)
  | x :: L, h, k+1 => by
    simp only [List.getD_cons_succ]
    exact getD_lt16 L (fun y hy => h y (by simp [hy])) k

theorem f4_lt (S : Nat) (k : Fin 4) : f4 S k < 16 := by
  unfold f4 bitsL
  apply getD_lt16
  intro x hx
  simp only [List.mem_filter, List.mem_range] at hx
  exact hx.1

theorem mC_walsh : ∀ l, 0 < l → l < 16 →
    6 + ∑ u ∈ Finset.range 16, dotp l u * (if isStdC u then 1 else 0) = 2 * mC l := by
  intro l h0 h16
  interval_cases l <;> simp [Finset.sum_range_succ, dotp, par4, mC, isStdC]


structure UC (C : BinaryCode 73) (U : Submodule F C) extends UF C U where
  w36 : ∀ u, 0 < u → u < 16 → wt (enc4 yU u).val = if isStdC u then 36 else 34
  mU : ∀ l, 0 < l → l < 16 → ncnt yU l = mC l

theorem uc_exists (p : ParentCore C U) (hC : TypeC U) : Nonempty (UC C U) := by
  obtain ⟨g⟩ := uf_exists p
  let W := fun u => wt (enc4 g.yU u).val
  let t := fun u => if W u = 36 then 1 else 0
  have hW : ∀ u, 0 < u → u < 16 → W u = 34 + 2 * t u := by
    intro u h0 h16
    rcases typeC_vals p g hC u h0 h16 with h | h <;> simp [t, W, h]

  let S := Replay.maskOf (fun u => decide (W u = 36)) (List.range 16)
  have hS : ∀ u < 16, S.testBit u = decide (W u = 36) := fun u hu => mask_bit _ u hu
  have chk := fl1C_all S (mask_lt _)
  have hyp : (!S.testBit 0 && count16 (fun u => S.testBit u) == 5 && evenAll S) = true := by
    have b0 : S.testBit 0 = false := by
      rw [hS 0 (by decide)]; simp [W, wt_enc4_zero]
    have c5 : count16 (fun u => S.testBit u) = 5 := by
      rw [count16_congr _ (fun u => decide (W u = 36)) hS, count16_filter]
      exact (subCount_eq p g 36).symm.trans hC.2
    have ev : evenAll S = true := by
      unfold evenAll lams
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      have w := walsh65 p g t hW (i+1) (by omega) (by omega)
      have e1 : count16 (fun u => S.testBit u && dotp (i+1) u == 1) =
          ((Finset.range 16).filter (fun u => W u = 36 ∧ dotp (i+1) u = 1)).card := by
        rw [count16_congr _ (fun u => decide (W u = 36 ∧ dotp (i+1) u = 1)), count16_filter]
        intro q hq
        rw [hS q hq]
        by_cases h1 : W q = 36 <;> by_cases h2 : dotp (i+1) q = 1 <;> simp [h1, h2]
      have e2 := sum_dot_t (i+1) (fun u => W u = 36)
      beta_reduce at e2
      simp only [t] at w
      beta_reduce
      rw [e1]
      simp only [beq_iff_eq]
      omega
    rw [b0, c5, ev]; rfl
  rw [chk1C, hyp] at chk
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at chk
  obtain ⟨cimg, cinj⟩ := chk
  unfold injG at cinj
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at cinj

  let s := f4 S
  have cinj' : ∀ u < 16, u = 0 ∨ ¬ xs s u = 0 := cinj
  have cimg' : ∀ u < 16, S.testBit (xs s u) = isStdC u := cimg
  clear cinj cimg
  have slt : ∀ k, s k < 16 := f4_lt S
  let yU : Fin 4 → C := fun k => enc4 g.yU (s k)
  have comp : ∀ u, enc4 yU u = enc4 g.yU (xs s u) := fun u => enc4_comp g.yU s u
  have xlt : ∀ u, xs s u < 16 := xs_lt s slt
  have ind : ∀ u < 16, enc4 yU u = 0 → u = 0 := by
    intro u hu h
    rw [comp] at h
    have := g.indepU _ (xlt u) h
    rcases cinj' u hu with h' | h'
    · exact h'
    · exact absurd this h'
  have w36 : ∀ u, 0 < u → u < 16 → wt (enc4 yU u).val = if isStdC u then 36 else 34 := by
    intro u h0 h16
    rw [comp]
    have hx0 : 0 < xs s u := by
      rcases cinj' u h16 with h' | h'
      · omega
      · omega
    have img := cimg' u h16
    rw [hS _ (xlt u)] at img
    cases hb : isStdC u
    · rw [hb] at img
      have h36 : ¬ W (xs s u) = 36 := of_decide_eq_false img
      rcases typeC_vals p g hC _ hx0 (xlt u) with h | h
      · simpa using h
      · exact absurd h h36
    · rw [hb] at img
      have h36 : W (xs s u) = 36 := of_decide_eq_true img
      simpa using h36
  let g' : UF C U := ⟨yU, fun k => enc4_mem g.yU g.inU (s k), ind⟩
  refine ⟨⟨g', w36, ?_⟩⟩
  intro l h0 h16
  have w := walsh65 p g' (fun u => if isStdC u then 1 else 0)
    (fun u h0 h16 => by
      show wt (enc4 yU u).val = _
      rw [w36 u h0 h16]; split <;> simp [*]) l h0 h16
  beta_reduce at w
  have m := mC_walsh l h0 h16
  show ncnt g'.yU l = mC l
  omega

end
end Binary73.TypeBC.Bridge

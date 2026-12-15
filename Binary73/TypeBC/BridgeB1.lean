import Binary73.TypeBC.BridgeC1
import Binary73.TypeBC.BridgeFin1B










namespace Binary73.TypeBC.Bridge
open BinaryBasics Binary58 CodeArithmetic Binary73.TypeBC.Model
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

variable {C : BinaryCode 73} {U : Submodule F C}


def tB (u : Nat) : Nat := if isStdB u then 1 else if u = 4 then 2 else 0

theorem typeB_vals (p : ParentCore C U) (g : UF C U) (hB : TypeB U) (u : Nat) (h0 : 0 < u)
    (h16 : u < 16) :
    wt (enc4 g.yU u).val = 34 ∨ wt (enc4 g.yU u).val = 36 ∨ wt (enc4 g.yU u).val = 38 := by
  have c34 := (subCount_eq p g 34).symm.trans hB.1
  have c36 := (subCount_eq p g 36).symm.trans hB.2.1
  have c38 := (subCount_eq p g 38).symm.trans hB.2.2
  let A := (Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = 34)
  let B := (Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = 36)
  let D := (Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = 38)
  have dis1 : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [A, B, Finset.mem_filter] at hx hx'; omega
  have dis2 : Disjoint (A ∪ B) D := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter] at hx hx'; omega
  have sub : A ∪ B ∪ D ⊆ (Finset.range 16).erase 0 := by
    intro x hx
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_erase] at hx ⊢
    rcases hx with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;>
      exact ⟨fun e => by subst e; rw [wt_enc4_zero] at h2; omega, h1⟩
  have card : (A ∪ B ∪ D).card = ((Finset.range 16).erase 0).card := by
    rw [Finset.card_union_of_disjoint dis2, Finset.card_union_of_disjoint dis1]
    simp only [A, B, D] at c34 c36 c38 ⊢
    rw [c34, c36, c38]; simp
  have eq := Finset.eq_of_subset_of_card_le sub card.ge
  have hu : u ∈ (Finset.range 16).erase 0 := by simp; omega
  rw [← eq] at hu
  simp only [A, B, D, Finset.mem_union, Finset.mem_filter] at hu
  rcases hu with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem mB_walsh : ∀ l, 0 < l → l < 16 →
    6 + ∑ u ∈ Finset.range 16, dotp l u * tB u = 2 * mB l := by
  intro l h0 h16
  interval_cases l <;> simp [Finset.sum_range_succ, dotp, par4, mB, tB, isStdB]

theorem cfirst_lt (a b w : Nat) : cfirst a b w < 16 := by
  unfold cfirst
  apply getD_lt16
  intro x hx
  simp only [List.mem_filter, List.mem_range] at hx
  exact hx.1

theorem gB_lt (S w : Nat) (hw : w < 16) (k : Fin 4) : gB S w k < 16 := by
  fin_cases k <;> simp [gB, f4_lt, cfirst_lt, hw]


structure UB (C : BinaryCode 73) (U : Submodule F C) extends UF C U where
  w36 : ∀ u, 0 < u → u < 16 → wt (enc4 yU u).val = 34 + 2 * tB u
  mU : ∀ l, 0 < l → l < 16 → ncnt yU l = mB l

theorem ub_exists (p : ParentCore C U) (hB : TypeB U) : Nonempty (UB C U) := by
  obtain ⟨g⟩ := uf_exists p
  let W := fun u => wt (enc4 g.yU u).val
  let t := fun u => if W u = 36 then 1 else if W u = 38 then 2 else 0
  have hW : ∀ u, 0 < u → u < 16 → W u = 34 + 2 * t u := by
    intro u h0 h16
    rcases typeB_vals p g hB u h0 h16 with h | h | h <;> simp [t, W, h]

  have c38 := (subCount_eq p g 38).symm.trans hB.2.2
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp c38
  have hwmem : w ∈ (Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = 38) := by
    rw [hw]; exact Finset.mem_singleton_self w
  simp only [Finset.mem_filter, Finset.mem_range] at hwmem
  obtain ⟨w16, w38⟩ := hwmem
  have wuniq : ∀ u < 16, W u = 38 → u = w := by
    intro u hu h
    have : u ∈ (Finset.range 16).filter (fun u => wt (enc4 g.yU u).val = 38) := by
      simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hu, h⟩
    rw [hw] at this; exact Finset.mem_singleton.mp this
  have w0 : w ≠ 0 := by
    intro e; subst e; simp [W, wt_enc4_zero] at w38

  let S := Replay.maskOf (fun u => decide (W u = 36)) (List.range 16)
  have hS : ∀ u < 16, S.testBit u = decide (W u = 36) := fun u hu => mask_bit _ u hu
  have chk := fl1B_all S (mask_lt _)
  have hyp : (!S.testBit 0 && count16 (fun u => S.testBit u) == 3 && evenAll S) = true := by
    have b0 : S.testBit 0 = false := by
      rw [hS 0 (by decide)]; simp [W, wt_enc4_zero]
    have c3 : count16 (fun u => S.testBit u) = 3 := by
      rw [count16_congr _ (fun u => decide (W u = 36)) hS, count16_filter]
      exact (subCount_eq p g 36).symm.trans hB.2.1
    have ev : evenAll S = true := by
      unfold evenAll lams
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      have wl := walsh65 p g t hW (i+1) (by omega) (by omega)
      have e1 : count16 (fun u => S.testBit u && dotp (i+1) u == 1) =
          ((Finset.range 16).filter (fun u => W u = 36 ∧ dotp (i+1) u = 1)).card := by
        rw [count16_congr _ (fun u => decide (W u = 36 ∧ dotp (i+1) u = 1)), count16_filter]
        intro q hq
        rw [hS q hq]
        by_cases h1 : W q = 36 <;> by_cases h2 : dotp (i+1) q = 1 <;> simp [h1, h2]
      have e2 := sum_dot_t (i+1) (fun u => W u = 36)
      beta_reduce at e2
      -- t = [36] + 2·[38]
      have split : ∑ u ∈ Finset.range 16, dotp (i+1) u * t u =
          ∑ u ∈ Finset.range 16, dotp (i+1) u * (if W u = 36 then 1 else 0) +
          2 * ∑ u ∈ Finset.range 16, dotp (i+1) u * (if W u = 38 then 1 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        simp only [t]
        by_cases h1 : W u = 36
        · have h2 : ¬ W u = 38 := by omega
          simp [h1, h2]
        · by_cases h2 : W u = 38 <;> simp [h1, h2] <;> ring
      rw [split] at wl
      beta_reduce
      rw [e1]
      simp only [beq_iff_eq]
      omega
    rw [b0, c3, ev]; rfl
  rw [chk1B, hyp] at chk
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at chk
  have cw := chk w w16
  have wS : S.testBit w = false := by rw [hS w w16]; simp [W, w38]
  rw [wS] at cw
  simp only [Bool.or_false, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true] at cw
  rcases cw with hw0 | ⟨cimg, cinj⟩
  · exact absurd hw0 (by simpa using w0)
  unfold injG at cinj
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at cinj
  let s := gB S w
  have cinj' : ∀ u < 16, u = 0 ∨ ¬ xs s u = 0 := cinj
  have cimg' : ∀ u < 16, S.testBit (xs s u) = isStdB u ∧ (xs s u == w) = (u == 4) := cimg
  clear cinj cimg
  have slt : ∀ k, s k < 16 := gB_lt S w w16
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
  have w36 : ∀ u, 0 < u → u < 16 → wt (enc4 yU u).val = 34 + 2 * tB u := by
    intro u h0 h16
    rw [comp]
    have hx0 : 0 < xs s u := by
      rcases cinj' u h16 with h' | h' <;> omega
    obtain ⟨i1, i2⟩ := cimg' u h16
    rw [hS _ (xlt u)] at i1
    show W (xs s u) = _
    unfold tB
    cases hb : isStdB u
    · rw [hb] at i1
      have h36 : ¬ W (xs s u) = 36 := of_decide_eq_false i1
      by_cases h4 : u = 4
      · subst h4
        have : xs s 4 = w := beq_iff_eq.mp (by rw [i2]; rfl)
        simp [this, w38, W]
      · have hf : (xs s u == w) = false := by rw [i2]; simpa using h4
        have hne : xs s u ≠ w := by simpa using hf
        have h38 : ¬ W (xs s u) = 38 := fun e => hne (wuniq _ (xlt u) e)
        rcases typeB_vals p g hB _ hx0 (xlt u) with h | h | h
        · simp [h4, W, h]
        · exact absurd h h36
        · exact absurd h h38
    · rw [hb] at i1
      have h36 : W (xs s u) = 36 := of_decide_eq_true i1
      simp [h36]
  let g' : UF C U := ⟨yU, fun k => enc4_mem g.yU g.inU (s k), ind⟩
  refine ⟨⟨g', w36, ?_⟩⟩
  intro l h0 h16
  have wl := walsh65 p g' tB (fun u h0 h16 => w36 u h0 h16) l h0 h16
  have m := mB_walsh l h0 h16
  show ncnt g'.yU l = mB l
  omega

end
end Binary73.TypeBC.Bridge

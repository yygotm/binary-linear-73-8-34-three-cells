import Binary73.Heavy71C.FirstCell
import Binary73.TypeBC.BridgeMain

namespace Binary73.ThreeCells
open BinaryBasics CodeArithmetic Binary58
open Binary73.TypeBC Binary73.TypeBC.Bridge Binary73.TypeBC.Model
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {C : BinaryCode 73} {U : Submodule F C}

theorem full_of_parentCore (p : ParentCore C U) : full C := by
  let S := (Intrinsic.support U)ᶜ
  let A (x : C) := signed S x.val
  have sCard : S.card = 8 := support_size p
  have uCard : Fintype.card U = 16 := by
    rw [Module.card_eq_pow_finrank (K:=F), dimU p]
    decide
  have bit : ∀ a : F, sign a = 1 - 2 * (if a ≠ 0 then 1 else 0 : ℤ) := by decide
  have formula (x : C) : A x = 8 - 2 * (bo (Intrinsic.support U) x : ℤ) := by
    unfold A signed bo
    change ∑ j ∈ S, sign (x.val j) = 8 - 2 * ((S.filter fun j => x.val j ≠ 0).card : ℤ)
    simp_rw [bit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    rw [Finset.sum_const, sCard]
    rfl
  have hupper (x : C) : A x ≤ if x ∈ U then 8 else 0 := by
    rw [formula x]
    split_ifs with hx
    · have : 0 ≤ (bo (Intrinsic.support U) x : ℤ) := Int.natCast_nonneg _
      omega
    · have := outer_ge4 p x hx
      omega
  have card_filter : (Finset.univ.filter (fun x : C => x ∈ U)).card = 16 := by
    have heq : Finset.univ.filter (fun x : C => x ∈ U) =
        (Finset.univ : Finset U).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext x
      simp
    rw [heq, Finset.card_map, Finset.card_univ, uCard]
  have upper : (∑ x : C, A x) ≤ 128 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hupper x)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_filter] at h
    norm_num at h
    exact h
  intro j hz
  have hj : j ∈ S := by
    simp only [S, Intrinsic.support, Finset.mem_compl, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_not]
    exact fun u => DFunLike.congr_fun hz u.val
  have hcol (i : Fin 73) : ∑ x : C, sign (x.val i) = if column C i = 0 then 256 else 0 := by
    have h := char_sum (column C i)
    rw [cardC p] at h
    exact h
  have lower : 256 ≤ ∑ x : C, A x := by
    unfold A signed
    rw [Finset.sum_comm]
    simp_rw [hcol]
    have h := Finset.single_le_sum (f := fun i : Fin 73 => if column C i = 0 then (256:ℤ) else 0)
      (s := S) (by intro i _; split_ifs <;> norm_num) hj
    simpa [hz] using h
  omega

theorem projective_of_parentCore (p : ParentCore C U) : Projective C := by
  have h := full_of_parentCore p
  refine ⟨h, ?_⟩
  intro i j hij
  by_contra ne
  exact no_repeated_nonzero Heavy71C.heavy71_proved C p.rank8 p.even p.distance ne (h i) hij

theorem excludes_ABC_cells (p : ParentCore C U)
    (kind : Intrinsic.TypeA U ∨ TypeB U ∨ TypeC U) : False := by
  rcases kind with hA | hBC
  · exact Heavy71C.first_cell_unconditional
      ⟨p.rank8, p.even, p.flag, hA, p.outside, p.delta144, p.distance⟩
  · exact excludes_BC_cells p (projective_of_parentCore p) hBC

theorem sum_terminal_weights (p : ParentCore C U) (g : UF C U) :
    ∑ u ∈ Finset.range 16, wt (enc4 g.yU u).val = 520 := by
  have total := ncnt_total g.yU
  rw [Finset.sum_range_succ', ncnt_zero p g] at total
  calc
    _ = ∑ u ∈ Finset.range 16, ∑ l ∈ Finset.range 16, ncnt g.yU l * dotp l u := by
      apply Finset.sum_congr rfl
      intro u hu
      exact wt_enc4 g.yU u (Finset.mem_range.mp hu)
    _ = ∑ l ∈ Finset.range 16, ncnt g.yU l * (∑ u ∈ Finset.range 16, dotp l u) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ l ∈ Finset.range 16, if l = 0 then 0 else 8 * ncnt g.yU l := by
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hz : l = 0
      · subst l
        simp [dotp_zero_left]
      · rw [ite_eq_right hz, dsum8 l (Nat.pos_of_ne_zero hz) (Finset.mem_range.mp hl), mul_comm]
    _ = 520 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, ite_false, ite_true, add_zero, ← Finset.mul_sum]
      omega

theorem partitions (c0 c1 c2 c3 c4 c5 : Nat)
    (count : c0+c1+c2+c3+c4+c5=15) (mass : c1+2*c2+3*c3+4*c4+5*c5=5)
    (notOne : c1+c3+c5 ≠ 1) :
    (c0=12 ∧ c1=2 ∧ c3=1) ∨ (c0=11 ∧ c1=3 ∧ c2=1) ∨ (c0=10 ∧ c1=5) := by
  have z5 : c5 = 0 := by
    by_contra hh
    apply notOne
    omega
  have z4 : c4 = 0 := by
    by_contra hh
    apply notOne
    omega
  rcases (show c3 = 0 ∨ c3 = 1 by omega) with h3 | h3
  · rcases (show c2 = 0 ∨ c2 = 1 ∨ c2 = 2 by omega) with h2 | h2 | h2 <;> omega
  · rcases (show c2 = 0 ∨ c2 = 1 by omega) with h2 | h2 <;> omega

theorem detecting : ∀ u : Fin 16, u.val ≠ 0 → ∃ l : Fin 16, dotp l.val u.val = 1 := by
  decide +kernel


set_option maxHeartbeats 1800000 in
theorem types_of_flag (p : ParentCore C U) :
    Intrinsic.TypeA U ∨ TypeB U ∨ TypeC U := by
  classical
  obtain ⟨g⟩ := uf_exists p
  let s := (Finset.range 16).erase 0
  let w (u : Nat) := wt (enc4 g.yU u).val
  let t (u : Nat) := (w u - 34) / 2
  have w0 : w 0 = 0 := wt_enc4_zero _
  have t0 : t 0 = 0 := by simp only [t,w0,Nat.zero_sub,Nat.zero_div]
  have hs (u : Nat) (hu : u ∈ s) : 0 < u ∧ u < 16 := by
    simp only [s,Finset.mem_erase,Finset.mem_range] at hu
    omega
  have hW (u : Nat) (u0 : 0 < u) (u16 : u < 16) : w u = 34 + 2*t u := by
    have hn : (enc4 g.yU u).val ≠ 0 := by
      intro e
      have := g.indepU u u16 (Subtype.ext e)
      omega
    have low : 34 ≤ w u := p.distance _ (enc4 g.yU u).property hn
    obtain ⟨k,hk⟩ := p.even (enc4 g.yU u)
    change w u = 2*k at hk
    dsimp [t]
    omega
  have sc : s.card = 15 := by decide
  have wtSum : ∑ u ∈ s, w u = 520 := by
    have eq := Finset.sum_erase_add (Finset.range 16) w (show 0 ∈ Finset.range 16 by decide)
    change (∑ u ∈ s, w u) + w 0 = _ at eq
    rw [w0, add_zero, sum_terminal_weights p g] at eq
    exact eq
  have mass : ∑ u ∈ s, t u = 5 := by
    have eq : ∑ u ∈ s, w u = ∑ u ∈ s, (34 + 2*t u) :=
      Finset.sum_congr rfl (fun u hu => hW u (hs u hu).1 (hs u hu).2)
    rw [Finset.sum_add_distrib,Finset.sum_const,sc,nsmul_eq_mul,← Finset.mul_sum,wtSum] at eq
    omega
  have bounded (u : Nat) (hu : u ∈ s) : t u < 6 := by
    have h := Finset.single_le_sum (f:=t) (fun i _ => Nat.zero_le (t i)) hu
    omega
  let c (j : Nat) := (s.filter (fun u => t u = j)).card
  have fiber (f : Nat → Nat) :
      ∑ j ∈ Finset.range 6, f j * c j = ∑ u ∈ s, f (t u) := by
    calc
      _ = ∑ j ∈ Finset.range 6, ∑ u ∈ s with t u = j, f (t u) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show f j * c j = ∑ u ∈ s with t u = j, f j by
          simp only [c,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]]
        apply Finset.sum_congr rfl
        intro u hu
        rw [(Finset.mem_filter.mp hu).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_range.mpr (bounded u hu)) _
  have count : c 0+c 1+c 2+c 3+c 4+c 5 = 15 := by
    simpa [Finset.sum_range_succ,sc] using fiber (fun _ => 1)
  have wm : c 1+2*c 2+3*c 3+4*c 4+5*c 5 = 5 := by
    simpa [Finset.sum_range_succ,mass] using fiber id
  have oddCard : (s.filter (fun u => t u % 2 = 1)).card = c 1+c 3+c 5 := by
    have eq : (∑ u ∈ s, t u % 2) = (s.filter fun u => t u % 2 = 1).card := by
      calc
        _ = ∑ u ∈ s, (if t u % 2 = 1 then 1 else 0 : Nat) := by
          apply Finset.sum_congr rfl
          intro u _
          split_ifs <;> omega
        _ = _ := by simpa only [Nat.cast_id] using
          (Finset.sum_boole (R := Nat) (fun u => t u % 2 = 1) s)
    simpa [Finset.sum_range_succ,eq] using (fiber (fun j => j % 2)).symm
  have notOne : c 1+c 3+c 5 ≠ 1 := by
    intro one
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (oddCard.trans one)
    have qmem : q ∈ s.filter (fun u => t u % 2 = 1) := by rw [hq]; simp
    obtain ⟨qh,qo⟩ := Finset.mem_filter.mp qmem
    obtain ⟨l,hl⟩ := detecting ⟨q,(hs q qh).2⟩ (Nat.ne_of_gt (hs q qh).1)
    have l0 : 0 < l.val := by
      by_contra! bad
      have e : l.val = 0 := by omega
      change dotp l.val q = 1 at hl
      rw [e,dotp_zero_left] at hl
      omega
    let a (u : Nat) := dotp l.val u * t u
    have other : 2 ∣ ∑ u ∈ s.erase q, a u := by
      apply Finset.dvd_sum
      intro u hu
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
      have e : t u % 2 ≠ 1 := by
        intro odd
        have hh : u ∈ s.filter (fun i => t i % 2 = 1) := Finset.mem_filter.mpr ⟨mem,odd⟩
        rw [hq,Finset.mem_singleton] at hh
        exact ne hh
      have dv : 2 ∣ t u := by omega
      exact dvd_mul_of_dvd_right dv _
    obtain ⟨k,hk⟩ := other
    have hlq : dotp l.val q = 1 := hl
    have aq : a q = t q := by change dotp l.val q * t q = t q; rw [hlq,one_mul]
    have elim := Finset.sum_erase_add s a qh
    rw [hk,aq] at elim
    have wz := walsh65 p g t hW l.val l0 l.isLt
    change 2 * ncnt g.yU l.val = 6 + (∑ u ∈ Finset.range 16, a u) at wz
    have drop := Finset.sum_erase_add (Finset.range 16) a (show 0 ∈ Finset.range 16 by decide)
    change (∑ u ∈ s, a u) + a 0 = _ at drop
    have z : a 0 = 0 := by simp [a,t0]
    rw [z,add_zero,← elim] at drop
    rw [← drop] at wz
    omega
  have countW (j : Nat) : Intrinsic.subCount U (34+2*j) = c j := by
    rw [subCount_eq p g]
    have sets : (Finset.range 16).filter (fun u => w u = 34 + 2*j) = s.filter (fun u => t u = j) := by
      ext u
      simp only [Finset.mem_filter,s,Finset.mem_erase,Finset.mem_range]
      constructor
      · rintro ⟨l,hh⟩
        have ne : u ≠ 0 := by intro e; subst u; rw [w0] at hh; omega
        refine ⟨⟨ne,l⟩,?_⟩
        have eq := hW u (Nat.pos_of_ne_zero ne) l
        omega
      · rintro ⟨⟨ne,l⟩,hh⟩
        exact ⟨l, (hW u (Nat.pos_of_ne_zero ne) l).trans (congrArg (fun n : Nat => 34 + 2*n) hh)⟩
    rw [sets]
  rcases partitions _ _ _ _ _ _ count wm notOne with hA | hB | hC
  · exact Or.inl ⟨(countW 0).trans hA.1,(countW 1).trans hA.2.1,(countW 3).trans hA.2.2⟩
  · exact Or.inr (Or.inl ⟨(countW 0).trans hB.1,(countW 1).trans hB.2.1,(countW 2).trans hB.2.2⟩)
  · exact Or.inr (Or.inr ⟨(countW 0).trans hC.1,(countW 1).trans hC.2⟩)

theorem excludes_flag_cell (p : ParentCore C U) : False :=
  excludes_ABC_cells p (types_of_flag p)

#print axioms excludes_ABC_cells
#print axioms types_of_flag
#print axioms excludes_flag_cell
#check @excludes_flag_cell

end Binary73.ThreeCells

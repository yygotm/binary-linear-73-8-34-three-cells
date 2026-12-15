import Binary73.E2Walsh109
import Binary73.FZero49
import Binary73.F2Plane99

/- The even transform bounds apply to the same s throughout. -/
namespace Binary73.E2T6
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Bounded (s : Fin 8 → ℤ) : Prop :=
  ∀ i : Fin 7, -8 ≤ Binary73.FZero.transform s i.succ ∧
    Binary73.FZero.transform s i.succ ≤ 8

/-- A second nonzero character, distinct from r, agrees at the two sites.
    The assertion also holds when the two sites coincide. -/
theorem agreeing_index : ∀ (r : Fin 7) (x y : Fin 8),
    ∃ i : Fin 7, i ≠ r ∧ Binary73.FZero.chi i.succ x = Binary73.FZero.chi i.succ y := by
  decide +kernel

/-- Project onto the side where the exceptional summands agree.
    The left hand side is twice the absolute mass there. -/
theorem same_bound {d s : Fin 8 → ℤ} {r : Fin 7} {ε : ℤ}
    (he : ε = 1 ∨ ε = -1)
    (sides : ∀ x, Binary73.E2T6.Side (d x) (ε * Binary73.FZero.chi r.succ x))
    (fit : ∀ x, |d x| ≤ s x) (total : (∑ x, s x) = 20)
    (off : Binary73.E2T6.Bounded s) :
    2 * (∑ x, |d x|) - 10 * Binary73.E2T6.freq d 5 ≤ 28 := by
  have point (x : Fin 8) :
      2*|d x| - 10*Binary73.E2T6.mark 5 (d x) ≤
        s x + ε * (Binary73.FZero.chi r.succ x * s x) := by
    have eq := (Binary73.E2T6.local_eq _ _ (sides x)).2.2
    have le := fit x
    rcases he with e | e <;>
      rcases Binary73.F2Hand99.sign_chi r.succ x with t | t <;>
      rw [e,t] at eq ⊢ <;> norm_num at eq ⊢ <;> omega
  have sums := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,total] at sums
  have upper : ε * Binary73.FZero.transform s r.succ ≤ 8 := by
    have b := off r
    rcases he with e | e <;> rw [e] <;> norm_num <;> omega
  unfold Binary73.FZero.transform at upper
  unfold Binary73.E2T6.freq
  omega

theorem exact_mass {d s : Fin 8 → ℤ} (fit : ∀ x, |d x| ≤ s x)
    (total : (∑ x, s x) = 20) (full : (∑ x, |d x|) = 20) (x : Fin 8) :
    s x = |d x| := by
  have le := Finset.single_le_sum (f := fun y => s y - |d y|)
    (fun i _ => sub_nonneg.mpr (fit i)) (Finset.mem_univ x)
  rw [Finset.sum_sub_distrib,total,full] at le
  have low := fit x
  omega

/-- If two differences have magnitude five, a nonzero character other
    than r reads their two contributions with the same sign. -/
theorem two_sites {d : Fin 8 → ℤ} (r : Fin 7)
    (two : Binary73.E2T6.freq d 5 = 2) :
    ∃ i : Fin 7, i ≠ r ∧
      ((∑ x, Binary73.FZero.chi i.succ x * Binary73.E2T6.mark 5 (d x)) = 2 ∨
       (∑ x, Binary73.FZero.chi i.succ x * Binary73.E2T6.mark 5 (d x)) = -2) := by
  rw [Binary73.E2T6.freq_card] at two
  have card : ((Finset.univ : Finset (Fin 8)).filter (fun x => |d x| = 5)).card = 2 := by
    omega
  obtain ⟨x,y,ne,sites⟩ := Finset.card_eq_two.mp card
  obtain ⟨i,ir,same⟩ := Binary73.E2T6.agreeing_index r x y
  refine ⟨i,ir,?_⟩
  have sumEq : (∑ z, Binary73.FZero.chi i.succ z * Binary73.E2T6.mark 5 (d z)) =
      Binary73.FZero.chi i.succ x + Binary73.FZero.chi i.succ y := by
    calc
      _ = ∑ z ∈ (Finset.univ : Finset (Fin 8)).filter (fun z => |d z| = 5),
          Binary73.FZero.chi i.succ z := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : |d z| = 5 <;> simp [Binary73.E2T6.mark,h]
      _ = _ := by
        rw [sites,Finset.sum_insert (by simp [ne]),Finset.sum_singleton]
  rw [sumEq,same]
  rcases Binary73.F2Hand99.sign_chi i.succ y with v | v <;> rw [v] <;> norm_num

/-- Subtract ε times the coefficient at the product character.
    Only the opposite-sign side contributes to this difference. -/
theorem projection {d s : Fin 8 → ℤ} {r : Fin 7} {ε : ℤ}
    (sides : ∀ x, Binary73.E2T6.Side (d x) (ε * Binary73.FZero.chi r.succ x))
    (exactS : ∀ x, s x = |d x|) (i j : Fin 7)
    (prod : ∀ x, Binary73.FZero.chi j.succ x =
      Binary73.FZero.chi i.succ x * Binary73.FZero.chi r.succ x) :
    Binary73.FZero.transform s i.succ - ε * Binary73.FZero.transform s j.succ =
      10 * (∑ x, Binary73.FZero.chi i.succ x * Binary73.E2T6.mark 5 (d x)) := by
  unfold Binary73.FZero.transform
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have eq := (Binary73.E2T6.local_eq _ _ (sides x)).2.2
  rw [prod x,exactS x]
  calc
    _ = Binary73.FZero.chi i.succ x *
        (|d x| - (ε * Binary73.FZero.chi r.succ x) * |d x|) := by ring
    _ = _ := by rw [eq] <;> ring

theorem impossible {d s : Fin 8 → ℤ} {a b : Fin 8}
    (h : Binary73.E2T6.Profile d a b) (cap : ∀ x, |d x| ≤ 6)
    (fit : ∀ x, |d x| ≤ s x) (total : (∑ x, s x) = 20)
    (off : Binary73.E2T6.Bounded s) : False := by
  obtain ⟨r,ε,he,sides⟩ := Binary73.E2T6.split_profile h cap
  have bound := Binary73.E2T6.same_bound he sides fit total off
  rcases Binary73.E2T6.masses sides (Binary73.E2T6.energy h) with
    ⟨full,two⟩ | ⟨small,none5⟩
  · have exactS := Binary73.E2T6.exact_mass fit total full
    obtain ⟨i,ir,signs⟩ := Binary73.E2T6.two_sites r two
    have ne : i.succ ≠ r.succ := by
      intro eq
      apply ir
      apply Fin.ext
      have v := congrArg Fin.val eq
      simp only [Fin.val_succ] at v
      omega
    obtain ⟨j,_,prod⟩ := (Binary73.E2T6.product_index i.succ r.succ).resolve_left ne
    have eq := Binary73.E2T6.projection sides exactS i j prod
    have bi := off i
    have bj := off j
    rcases he with e | e <;> rw [e] at eq <;> norm_num at eq <;> omega
  · omega

#check Binary73.E2T6.Bounded
#check Binary73.E2T6.agreeing_index
#check Binary73.E2T6.same_bound
#check Binary73.E2T6.exact_mass
#check Binary73.E2T6.two_sites
#check Binary73.E2T6.projection
#check Binary73.E2T6.impossible

#print axioms Binary73.E2T6.Bounded
#print axioms Binary73.E2T6.agreeing_index
#print axioms Binary73.E2T6.same_bound
#print axioms Binary73.E2T6.exact_mass
#print axioms Binary73.E2T6.two_sites
#print axioms Binary73.E2T6.projection
#print axioms Binary73.E2T6.impossible

end Binary73.E2T6

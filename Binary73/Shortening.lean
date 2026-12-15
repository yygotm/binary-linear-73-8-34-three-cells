import Binary73.Types

namespace Binary73
open BinaryBasics CodeArithmetic Binary58 BinaryD26
open scoped BigOperators Classical

private theorem colPair {D : BinaryCode 71} (hp : Projective D) (i j : Fin 71) :
    (∑ x : D, sign (x.val i) * sign (x.val j)) =
      if i=j then (Fintype.card D : ℤ) else 0 := by
  simp_rw [← sign_add]
  have hz : column D i + column D j = 0 ↔ i = j := by
    constructor
    · intro h
      apply hp.2
      ext x
      have eq := DFunLike.congr_fun h x
      change x.val i + x.val j = 0 at eq
      exact (show ∀ a b : F, a+b=0 → a=b by decide) _ _ eq
    · rintro rfl
      ext x
      change x.val i + x.val i = 0
      exact (show ∀ a : F, a+a=0 by decide) _
  have h := char_sum (column D i + column D j)
  rw [if_congr hz rfl rfl] at h
  exact h

private def S (D : BinaryCode 71) (a : Fin 71 → ℤ) (x : D) := ∑ i, a i * sign (x.val i)

private theorem sumS {D : BinaryCode 71} (hp : Projective D) (a : Fin 71 → ℤ) :
    ∑ x : D, S D a x = 0 := by
  unfold S
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.mul_sum]
  have h := char_sum (column D i)
  rw [if_neg (hp.1 i)] at h
  change (∑ x : D, sign (x.val i)) = 0 at h
  rw [h, mul_zero]

private theorem gram {D : BinaryCode 71} (hp : Projective D) (a b : Fin 71 → ℤ) :
    ∑ x : D, S D a x * S D b x = (Fintype.card D : ℤ) * ∑ i, a i * b i := by
  have ex (x : D) : S D a x * S D b x =
      ∑ i, ∑ j, (a i*b j)*(sign (x.val i)*sign (x.val j)) := by
    unfold S
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [ex]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, colPair hp]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def coeff (y : Word 71) (i : Fin 71) := sign (y i)

private theorem affineSum (D : BinaryCode 71) (y : Word 71) (x : D) :
    S D (coeff y) x = 71 - 2 * (wt (y + x.val) : ℤ) := by
  simpa [S, coeff, signed, Pi.add_apply, sign_add] using (signed_univ (y+x.val))

/-- After deleting the two repeated 1's, no coset of a shortened [71,7,34]
can have all its weights at least 32. The Heavy71 statement is an argument. -/
theorem no_shortened_coset (heavy : Heavy71) (D : BinaryCode 71)
    (hr : rank D = 7) (he : EvenCode D) (hd : HasMinDistanceAtLeast D 34)
    (y : Word 71) (coset : ∀ x : D, 32 ≤ wt (y+x.val)) : False := by
  have hf := full_at_griesmer hr hd (by decide)
  have hp : Projective D := by
    refine ⟨hf, fun i j eq => ?_⟩
    by_contra ne
    obtain ⟨E,hk,hm⟩ := shorten_equal_columns (m:=69) (k:=6) hr hd hf ne eq (by decide)
    have h := griesmer_length hk hm
    exact (by decide : ¬g 6 34 ≤ 69) h
  obtain ⟨c,hc⟩ := heavy D hr he hp hd (exists_weight_eq hr hd (by decide))
  have cardD : Fintype.card D = 128 := by
    rw [Module.card_eq_pow_finrank (K:=F)]
    change Fintype.card F ^ rank D = _
    rw [hr, ZMod.card]
    decide
  let a := coeff y
  let b := coeff (y+c.val)
  have dotab : (∑ i, a i * b i) = 71 - 2*(wt c.val : ℤ) := by
    have site (i : Fin 71) : a i * b i = sign (c.val i) := by
      change sign (y i) * sign (y i + c.val i) = _
      rw [sign_add, ← mul_assoc]
      have h := (show ∀ z : F, sign z * sign z = 1 by decide) (y i)
      rw [h,one_mul]
    calc
      _ = ∑ i, sign (c.val i) := Finset.sum_congr rfl (fun i _ => site i)
      _ = _ := signed_univ c.val
  have prod := gram hp a b
  rw [cardD,dotab] at prod
  have nonneg : 0 ≤ ∑ x : D, (7-S D a x)*(7-S D b x) := by
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg
    · change 0 ≤ 7-S D (coeff y) x
      rw [affineSum]; have h := coset x; omega
    · change 0 ≤ 7-S D (coeff (y+c.val)) x
      rw [affineSum]; have h := coset (c+x)
      change 32 ≤ wt (y+(c.val+x.val)) at h
      rw [← add_assoc] at h
      omega
  have expand (x : D) : (7-S D a x)*(7-S D b x) =
      49 - 7*S D a x - 7*S D b x + S D a x*S D b x := by ring
  simp_rw [expand] at nonneg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sumS hp a, sumS hp b, prod] at nonneg
  simp [cardD] at nonneg
  omega

end Binary73

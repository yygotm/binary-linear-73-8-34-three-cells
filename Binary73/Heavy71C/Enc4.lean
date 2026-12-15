import Binary73.Heavy71C.Points
import Binary73.Heavy71C.Comp38b
import Binary73.BitRows








namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators

def cube4 (j : Fin 16) : Word 4 := bits j.val

theorem cube4_inj : ∀ a b : Fin 16, cube4 a = cube4 b → a = b := by decide +kernel

theorem cube4_bij : Function.Bijective cube4 :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun a b h => cube4_inj a b h, by simp [Word, ZMod.card]⟩

noncomputable def cubeE : Fin 16 ≃ Word 4 := Equiv.ofBijective cube4 cube4_bij

theorem cubeE_apply (j : Fin 16) : cubeE j = cube4 j := rfl

theorem dot_par : ∀ a b : Fin 16,
    decide (dot (cube4 a) (cube4 b) = 1) = par4 (b.val &&& a.val) := by decide +kernel

theorem cube4_xor (a b : Fin 16) (h : a.val ^^^ b.val < 16) :
    cube4 ⟨a.val ^^^ b.val, h⟩ = cube4 a + cube4 b := bits_xor a.val b.val

theorem xor_lt16 (a b : ℕ) (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 :=
  Nat.xor_lt_two_pow (n := 4) ha hb

theorem word_add_self {k : ℕ} (x : Word k) : x + x = 0 := by
  ext i; exact (by decide : ∀ c : F, c + c = 0) _

theorem countP_range (p : ℕ → Bool) (n : ℕ) :
    (List.range n).countP p = ∑ i : Fin n, if p i.val then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Fin.sum_univ_castSucc]
    simp [List.countP_cons]


def maskOf (S : Finset (Word 4)) : ℕ := Nat.ofBits (fun j : Fin 16 => decide (cube4 j ∈ S))

theorem testBit_maskOf (S : Finset (Word 4)) (j : Fin 16) :
    (maskOf S).testBit j.val = decide (cube4 j ∈ S) :=
  Nat.testBit_ofBits_lt _ j.val j.isLt

theorem maskOf_lt (S : Finset (Word 4)) : maskOf S < 65536 := by
  have := Nat.ofBits_lt_two_pow (fun j : Fin 16 => decide (cube4 j ∈ S))
  simpa [maskOf] using this

theorem ones_eq_sum (m y : ℕ) :
    ones m y = ∑ i : Fin 16, if (m.testBit i.val && par4 (i.val &&& y)) then 1 else 0 :=
  countP_range _ 16

theorem ones_congr {m m' : ℕ} (h : ∀ j : Fin 16, m.testBit j.val = m'.testBit j.val) (y : ℕ) :
    ones m y = ones m' y := by
  rw [ones_eq_sum, ones_eq_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j])

theorem card_eq_univ_filter {k : ℕ} (S : Finset (Word k)) (P : Word k → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ s : Word k, if s ∈ S ∧ P s then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext s; simp

theorem ones_maskOf (S : Finset (Word 4)) (y : Fin 16) :
    ones (maskOf S) y.val = cnt1 S (cube4 y) := by
  unfold cnt1
  rw [ones_eq_sum, card_eq_univ_filter, ← Equiv.sum_comp cubeE]
  apply Finset.sum_congr rfl
  intro j _
  rw [testBit_maskOf, cubeE_apply, ← dot_par y j]
  by_cases hj : cube4 j ∈ S <;> by_cases hd : dot (cube4 y) (cube4 j) = 1 <;> simp [hj, hd]

theorem cnt_maskOf (S : Finset (Word 4)) : cnt (maskOf S) = S.card := by
  have h1 : cnt (maskOf S) = ∑ i : Fin 16, if (maskOf S).testBit i.val then 1 else 0 :=
    countP_range _ 16
  have h2 := card_eq_univ_filter S (fun _ => True)
  simp only [Finset.filter_true, and_true] at h2
  rw [h1, h2, ← Equiv.sum_comp cubeE]
  apply Finset.sum_congr rfl
  intro j _
  rw [testBit_maskOf, cubeE_apply]
  by_cases hj : cube4 j ∈ S <;> simp [hj]


def shiftS (S : Finset (Word 4)) (t : Word 4) : Finset (Word 4) := S.image (fun s => s + t)

theorem mem_shiftS (S : Finset (Word 4)) (t x : Word 4) : x ∈ shiftS S t ↔ x + t ∈ S := by
  unfold shiftS
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    rwa [add_assoc, word_add_self, add_zero]
  · intro h
    exact Finset.mem_image.mpr ⟨x + t, h, by rw [add_assoc, word_add_self, add_zero]⟩

theorem card_shiftS (S : Finset (Word 4)) (t : Word 4) : (shiftS S t).card = S.card :=
  Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)

theorem onesSh_maskOf (S : Finset (Word 4)) (τ y : Fin 16) :
    onesSh (maskOf S) τ.val y.val = cnt1 (shiftS S (cube4 τ)) (cube4 y) := by
  rw [← ones_maskOf, ones_eq_sum]
  have h : onesSh (maskOf S) τ.val y.val =
      ∑ i : Fin 16, if ((maskOf S).testBit (i.val ^^^ τ.val) && par4 (i.val &&& y.val)) then 1 else 0 :=
    countP_range _ 16
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  have hx := xor_lt16 j.val τ.val j.isLt τ.isLt
  have e1 : (maskOf S).testBit (j.val ^^^ τ.val) = decide (cube4 ⟨j.val ^^^ τ.val, hx⟩ ∈ S) :=
    testBit_maskOf S ⟨j.val ^^^ τ.val, hx⟩
  rw [e1, testBit_maskOf, cube4_xor j τ hx]
  have : (cube4 j ∈ shiftS S (cube4 τ)) ↔ (cube4 j + cube4 τ ∈ S) := mem_shiftS S _ _
  simp only [this]


def linL (c0 c1 c2 c3 : ℕ) : Word 4 →ₗ[F] Word 4 :=
  rowEncoder [((0 : Fin 4), c0), (1, c1), (2, c2), (3, c3)]

theorem linL_cube4 (c0 c1 c2 c3 : ℕ) (x : Fin 16) :
    linL c0 c1 c2 c3 (cube4 x) = bits (lin c0 c1 c2 c3 x.val) := by
  change bits (maskSum _ (bits x.val)) = _
  congr 1
  fin_cases x <;> simp [maskSum, pick, lin, bits, Nat.testBit, Nat.xor_assoc]

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.ones_maskOf
#print axioms Binary73.Heavy71C.onesSh_maskOf
#print axioms Binary73.Heavy71C.linL_cube4

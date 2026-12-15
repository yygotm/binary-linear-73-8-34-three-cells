import Binary73.FParam49
namespace Binary73.FZero
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators
def num4 (w : Word 4) : Fin 16 := ⟨(∑ i, (w i).val*2^i.val)%16, Nat.mod_lt _ (by decide)⟩
def word4 : Fin 16 ≃ Word 4 where
  toFun u := bits u.val
  invFun := num4
  left_inv := by decide +kernel
  right_inv := by decide +kernel
theorem word4_add : ∀ u v : Fin 16, word4 (u ^^^ v) = word4 u + word4 v := by decide +kernel
def A (m : Nat) (x : Word 4) := word4 (image m (word4.symm x))
theorem A_word (m : Nat) (u : Fin 16) : A m (word4 u) = word4 (image m u) := by simp [A]
theorem A_zero (m : Nat) : A m 0 = word4 (image m 0) := by
  change A m (word4 0) = _
  exact A_word m 0
theorem A_add {m : Nat} (hm : Allowed m) (x y : Word 4) :
    A m (x+y) = A m x + A m y + A m 0 := by
  obtain ⟨u,rfl⟩ := word4.surjective x
  obtain ⟨v,rfl⟩ := word4.surjective y
  rw [← word4_add, A_word, A_word, A_word, A_zero,hm.2.2.2.2,word4_add,word4_add]

theorem double4 (x : Word 4) : x+x=0 := by
  funext i
  exact (by decide : ∀ a : F, a+a=0) (x i)

def linearPart (m : Nat) (h : Allowed m) : Word 4 →ₗ[F] Word 4 where
  toFun x := A m x + A m 0
  map_add' x y := by rw [A_add h]; abel
  map_smul' a x := by
    rcases (by decide : ∀ a : F, a=0 ∨ a=1) a with rfl|rfl <;> simp [double4]
theorem part_inj (m : Nat) (h : Allowed m) : Function.Injective (linearPart m h) := by
  intro x y eq
  change A m x + A m 0 = A m y + A m 0 at eq
  have eqA := add_right_cancel eq
  exact word4.symm.injective (h.1.1 (word4.injective eqA))
/-- Extend the affine relabelling of f+U to a genuine change of the seven generators.
    Forward direction: original labels to normalized labels. Pull an encoder back along the inverse. -/
def changeH (m : Nat) (h : Allowed m) : (Word 4 × Word 3) →ₗ[F] (Word 4 × Word 3) where
  toFun x := (linearPart m h x.1 + x.2 0 • A m 0, x.2)
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> try rfl
    change linearPart m h (x.1+y.1) + (x.2 0+y.2 0) • A m 0 = _
    rw [map_add,add_smul]
    change _ = (linearPart m h x.1 + x.2 0 • A m 0) + (linearPart m h y.1 + y.2 0 • A m 0)
    abel
  map_smul' a x := by
    rcases (by decide : ∀ a : F, a=0 ∨ a=1) a with rfl|rfl <;> simp
noncomputable def changeHEquiv (m : Nat) (h : Allowed m) :
    (Word 4 × Word 3) ≃ₗ[F] (Word 4 × Word 3) :=
  LinearEquiv.ofBijective (changeH m h) (Finite.injective_iff_bijective.mp (by
    rintro ⟨x,z⟩ ⟨y,t⟩ he
    obtain rfl : z=t := congrArg Prod.snd he
    refine Prod.ext ?_ ?_ <;> try rfl
    exact part_inj m h (add_right_cancel (congrArg Prod.fst he))))
theorem moves_f (m : Nat) (h : Allowed m) (u : Fin 16) :
    changeHEquiv m h (word4 u, bits 1) = (word4 (image m u), bits 1) := by
  refine Prod.ext ?_ ?_ <;> try rfl
  change (A m (word4 u) + A m 0) + (bits 1 : Word 3) 0 • A m 0 = _
  rw [show (bits 1 : Word 3) 0 = 1 by decide,one_smul, add_assoc,double4,add_zero,A_word]
theorem preserves_U (m : Nat) (h : Allowed m) (x : Word 4) :
    changeHEquiv m h (x,0) = (linearPart m h x,0) := by
  refine Prod.ext ?_ ?_ <;> try rfl
  change linearPart m h x + (0:F) • A m 0 = _
  simp

/-- The first two odd labels evaluate independently on K={0,1,2,3}.
    Apply this once for e and once for the third direction. -/
theorem lift_two_bits : ∀ a b : Bool, ∃ k : Fin 4,
    ((countBits 4 (k.val &&& 1))%2 == 1) = a ∧ ((countBits 4 (k.val &&& 3))%2 == 1) = b := by
  decide +kernel
#print axioms Binary73.FZero.moves_f
end Binary73.FZero

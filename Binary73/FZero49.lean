import Binary73.BitRows
namespace Binary73.FZero
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators

def chi (i x : Fin 8) : Int :=
  if countBits 3 (i.val &&& x.val) % 2 = 0 then 1 else -1
def evenIndex (x : Fin 8) : Fin 16 := ⟨2*x.val,by omega⟩
def oddIndex (x : Fin 8) : Fin 16 := ⟨2*x.val+1,by omega⟩
def difference (k : Fin 16 → Nat) (x : Fin 8) : Int := (k (evenIndex x) : Int) - k (oddIndex x)
def transform (d : Fin 8 → Int) (i : Fin 8) := ∑ x, chi i x * d x
def limitRow (k : Fin 16 → Nat) := (∑ u, k u) = 8 ∧ ∀ i, transform (difference k) i ∈ ({2,-2} : Finset Int)
theorem ortho : ∀ x y : Fin 8, (∑ i : Fin 8, chi i x * chi i y) = if x = y then 8 else 0 := by
  decide +kernel
theorem inverse (d : Fin 8 → Int) (x : Fin 8) :
    (∑ i, chi i x * transform d i) = 8 * d x := by
  simp only [transform, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ortho]
  simp [ite_mul]

def signedMask (b : Fin 256) (i : Fin 8) : Int := if b.val.testBit i.val then -2 else 2
def numerator (b : Fin 256) (x : Fin 8) := ∑ i, chi i x * signedMask b i
def base (b : Fin 256) (x : Fin 8) := numerator b x / 8
def integral (b : Fin 256) := ∀ x, numerator b x % 8 = 0
def extra (k : Fin 16 → Nat) (x : Fin 8) := min (k (evenIndex x)) (k (oddIndex x))
theorem signs {k : Fin 16 → Nat} (hk : limitRow k) :
    ∃ b : Fin 256, integral b ∧ ∀ x, base b x = difference k x := by
  let w : Word 8 := fun i => if transform (difference k) i = -2 then 1 else 0
  let b := cube.symm w
  have hb : (bits b.val : Word 8) = w := cube.apply_symm_apply w
  have co (i : Fin 8) : signedMask b i = transform (difference k) i := by
    have z := hk.2 i
    simp only [Finset.mem_insert,Finset.mem_singleton] at z
    have hi := congrFun hb i
    change (if b.val.testBit i.val then (1:F) else 0) = (if transform (difference k) i = -2 then 1 else 0) at hi
    rcases z with z|z <;> cases bt : b.val.testBit i.val <;> simp_all [signedMask]
  have he (x : Fin 8) : numerator b x = 8 * difference k x := by
    simp only [numerator,co,inverse]
  exact ⟨b,fun x => by simp [he],fun x => by simp [base,he]⟩

/-- Every actual row is recovered from its Walsh signs and the common mass in each pair. -/
theorem recover {k : Fin 16 → Nat} (hk : limitRow k) :
    ∃ b : Fin 256, integral b ∧
      (∀ x, k (evenIndex x) = (base b x).toNat + extra k x ∧
            k (oddIndex x) = (-base b x).toNat + extra k x) ∧
      (∑ x, extra k x) ≤ 3 := by
  obtain ⟨b,hi,hb⟩ := signs hk
  have components (x) : k (evenIndex x) = (base b x).toNat + extra k x ∧
      k (oddIndex x) = (-base b x).toNat + extra k x := by
    rw [hb]
    unfold difference extra
    omega
  refine ⟨b,hi,components,?_⟩
  have positive : ∃ x, (base b x).toNat + (-base b x).toNat > 0 := by
    by_contra! h
    have hz (x) : difference k x = 0 := by have := h x; rw [←hb x]; omega
    have z := hk.2 0
    simp [transform,hz] at z
  obtain ⟨x,hx⟩ := positive
  have pairs : (∑ x : Fin 8, (k (evenIndex x) + k (oddIndex x))) = ∑ i, k i := by
    simp only [Fin.sum_univ_succ,evenIndex,oddIndex]
    change (k 0 + k 1) + ((k 2 + k 3) + ((k 4 + k 5) + ((k 6 + k 7) + ((k 8 + k 9) + ((k 10 + k 11) + ((k 12 + k 13) + ((k 14 + k 15) + (0)))))))) = k 0 + (k 1 + (k 2 + (k 3 + (k 4 + (k 5 + (k 6 + (k 7 + (k 8 + (k 9 + (k 10 + (k 11 + (k 12 + (k 13 + (k 14 + (k 15 + (0))))))))))))))))
    omega
  have total : (∑ x, ((base b x).toNat + (-base b x).toNat)) + 2*(∑ x, extra k x) = 8 := by
    apply Eq.trans _ (pairs.trans hk.1)
    rw [Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    have h := components z
    omega
  have lower := Finset.single_le_sum (f:=fun z => (base b z).toNat + (-base b z).toNat)
    (fun z _ => Nat.zero_le _) (Finset.mem_univ x)
  omega
#print axioms Binary73.FZero.recover
end Binary73.FZero

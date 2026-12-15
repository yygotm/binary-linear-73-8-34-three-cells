import Binary73.Incidence51
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Binary73.F4Rank62
open BinaryBasics Binary58 CodeArithmetic Trunk51
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local instance : Finite (Module.Dual F (Word 4)) :=
  Finite.of_injective (fun l : Module.Dual F (Word 4) => (l : Word 4 → F)) DFunLike.coe_injective
local instance : Fintype Domain := Fintype.ofFinite _

/-- The indices are occurrences, not distinct values of the point function. -/
abbrev Kept (A : Domain →ₗ[F] Word 8) := {i : Fin 8 // i ∉ isolated A}

def restrictImage (A : Domain →ₗ[F] Word 8) : A.range →ₗ[F] (Kept A → F) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def remainingEval (A : Domain →ₗ[F] Word 8) : Domain →ₗ[F] (Kept A → F) :=
  (restrictImage A).comp A.rangeRestrict

theorem ker_iff_supported (A : Domain →ₗ[F] Word 8) (x : A.range) :
    x ∈ (restrictImage A).ker ↔ ∀ i : Fin 8, i ∉ isolated A → x.val i = 0 := by
  constructor
  · intro h i hi
    exact congrFun (LinearMap.mem_ker.mp h) (⟨i,hi⟩ : Kept A)
  · intro h
    exact LinearMap.mem_ker.mpr (funext fun i => h i.val i.property)

/-- Reading only the isolated coordinates is injective on the restriction
    kernel. Conversely, the kernel contains their independent unit vectors. -/
theorem kernel_finrank (A : Domain →ₗ[F] Word 8) :
    Module.finrank F (restrictImage A).ker = (isolated A).card := by
  let J := isolated A
  let K := (restrictImage A).ker
  let readJ : K →ₗ[F] (↥J → F) := {
    toFun := fun x i => x.val.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective readJ := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · exact congrFun eq (⟨i,hi⟩ : J)
    · exact ((ker_iff_supported A x.val).mp x.property i hi).trans
        ((ker_iff_supported A y.val).mp y.property i hi).symm
  have upper := LinearMap.finrank_le_finrank_of_injective (f := readJ) inj
  rw [Module.finrank_pi, Fintype.card_coe] at upper
  let units (i : J) : K := by
    refine ⟨⟨unitAt i.val, (Finset.mem_filter.mp i.property).2⟩, ?_⟩
    apply (ker_iff_supported A _).mpr
    intro k hk
    have ne : k ≠ i.val := by
      intro eq
      apply hk
      rw [eq]
      exact i.property
    change (Pi.single i.val 1 : Word 8) k = 0
    exact Pi.single_eq_of_ne ne _
  let forget : K →ₗ[F] Word 8 := A.range.subtype.comp K.subtype
  have ambient : LinearIndependent F (fun i : J => unitAt i.val) :=
    (Pi.linearIndependent_single_one (Fin 8) F).comp _ Subtype.val_injective
  have independent : LinearIndependent F units := by
    apply LinearIndependent.of_comp forget
    exact ambient
  have lower := independent.fintype_card_le_finrank
  rw [Fintype.card_coe] at lower
  exact Nat.le_antisymm upper lower

/-- The rank in the conclusion is the rank of the evaluation on the retained
    occurrences, with the original affine-functional domain. -/
theorem rank_drop (A : Domain →ₗ[F] Word 8) :
    Module.finrank F (remainingEval A).range + (isolated A).card =
      Module.finrank F A.range := by
  have same : (remainingEval A).range = (restrictImage A).range :=
    LinearMap.range_comp_of_range_eq_top _ A.range_rangeRestrict
  rw [same, ← kernel_finrank A]
  exact LinearMap.finrank_range_add_finrank_ker (restrictImage A)

def affDim {ι : Type*} (u : ι → Word 4) : ℕ := Module.finrank F (vectorSpan F (Set.range u))

def keptPoints (pts : Fin 8 → Word 4) (i : Kept (affineEval pts)) : Word 4 := pts i.val

private theorem domain_dim : Module.finrank F Domain = 5 := by
  simp [Domain,Word,F,Module.finrank_prod]

/-- Read the affine dimension in its geometric sense. A point is required so
    that the constant term of a vanishing affine functional is determined. -/
private theorem eval_rank {ι : Type*} [Fintype ι] (u : ι → Word 4) (base : ι)
    (A : Domain →ₗ[F] (ι → F)) (ev : ∀ a i, A a i = a.1 + a.2 (u i)) :
    Module.finrank F A.range = affDim u + 1 := by
  let W := vectorSpan F (Set.range u)
  have spanEq : W = Submodule.span F (Set.range fun i => u i - u base) :=
    vectorSpan_range_eq_span_range_vsub_right F u base
  have ann (l : Module.Dual F (Word 4)) :
      l ∈ W.dualAnnihilator ↔ ∀ i, l (u i) = l (u base) := by
    have criterion : W ≤ l.ker ↔ ∀ i, l (u i) = l (u base) := by
      rw [spanEq, Submodule.span_le]
      constructor
      · intro h i
        have hv : u i - u base ∈ l.ker := h ⟨i,rfl⟩
        simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero] using hv
      · rintro h _ ⟨i,rfl⟩
        change l (u i - u base) = 0
        rw [map_sub, h i, sub_self]
    constructor
    · intro h
      apply criterion.mp
      intro x hx
      exact (Submodule.mem_dualAnnihilator l).mp h x hx
    · intro h
      exact (Submodule.mem_dualAnnihilator l).mpr (fun x hx => criterion.mpr h hx)
  have vanish (a : Domain) : a ∈ A.ker ↔ ∀ i, a.1 + a.2 (u i) = 0 := by
    constructor
    · intro h i
      exact (ev a i).symm.trans (congrFun (LinearMap.mem_ker.mp h) i)
    · intro h
      exact LinearMap.mem_ker.mpr (funext fun i => (ev a i).trans (h i))
  let toAnn : A.ker →ₗ[F] W.dualAnnihilator := {
    toFun := fun a => ⟨a.val.2, (ann a.val.2).mpr (fun i =>
      add_left_cancel (((vanish a.val).mp a.property i).trans
        ((vanish a.val).mp a.property base).symm))⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective toAnn := by
    intro x y eq
    have eqLin : x.val.2 = y.val.2 := congrArg Subtype.val eq
    apply Subtype.ext
    refine Prod.ext ?_ eqLin
    have hx := (vanish x.val).mp x.property base
    have hy := (vanish y.val).mp y.property base
    rw [eqLin] at hx
    exact add_right_cancel (hx.trans hy.symm)
  have sur : Function.Surjective toAnn := by
    intro l
    let a : Domain := (-l.val (u base), l.val)
    have hz : a ∈ A.ker := (vanish a).mpr (fun i => by
      change -(l.val (u base)) + l.val (u i) = 0
      rw [(ann l.val).mp l.property i, neg_add_cancel])
    exact ⟨⟨a,hz⟩,rfl⟩
  have kerDim := (LinearEquiv.ofBijective toAnn ⟨inj,sur⟩).finrank_eq
  have dualDim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have rn := LinearMap.finrank_range_add_finrank_ker A
  have ambientDim : Module.finrank F (Word 4) = 4 := by simp [Word,F]
  rw [ambientDim] at dualDim
  rw [domain_dim] at rn
  change Module.finrank F A.range = Module.finrank F W + 1
  omega

def FourCases (r j : ℕ) : Prop :=
  (r = 4 ∧ j = 4) ∨ (r = 3 ∧ j = 2) ∨ (r = 2 ∧ j = 1)

private theorem solve_four (r j : ℕ) (hr : r ≤ 4) (hj : j ≤ r)
    (eq : 4 = 2^(4-r)*j) : FourCases r j := by
  unfold FourCases
  interval_cases r <;> norm_num at * <;> omega

-- Compatibility with the legacy existential result. Its existential r,j
-- do not identify the rank or the isolated set of this particular map.
example (pts : Fin 8 → Word 4) (h4 : hits (affineEval pts) = 4) :
    ∃ r j, FourCases r j ∧ hits (affineEval pts) = 2^(4-r)*j := by
  obtain ⟨r,j,hr,hj,eq⟩ := incidence_eq_two pts
  exact ⟨r,j,solve_four r j hr hj (h4.symm.trans eq),eq⟩

private theorem hits_of_image (A : Domain →ₗ[F] Word 8) :
    hits A = 2^(Module.finrank F A.ker) * (isolated A).card := by
  unfold hits
  change (∑ i ∈ isolated A, (Finset.univ.filter fun x : Domain => A x = unitAt i).card) = _
  rw [Finset.sum_congr rfl (fun i hi => singleton_fiber A hi)]
  simp [Nat.mul_comm]



theorem hits_four_structure (pts : Fin 8 → Word 4) (h4 : hits (affineEval pts) = 4) :
    let r := affDim pts
    let j := (isolated (affineEval pts)).card
    FourCases r j ∧ affDim (keptPoints pts) + j = r ∧ affDim (keptPoints pts) ≤ 1 := by
  let A := affineEval pts
  let r := affDim pts
  let j := (isolated A).card
  have fullRank : Module.finrank F A.range = r + 1 := eval_rank pts 0 A (fun _ _ => rfl)
  have nr := LinearMap.finrank_range_add_finrank_ker A
  rw [domain_dim] at nr
  have one : (fun _ => 1 : Word 8) ∈ A.range := ⟨(1,0),by ext; simp [A,affineEval]⟩
  have jlt : j < Module.finrank F A.range := unit_bound A one
  have small : r ≤ 4 := by omega
  have kerDim : Module.finrank F A.ker = 4-r := by omega
  have factor : 4 = 2^(4-r)*j := by
    calc
      4 = hits A := h4.symm
      _ = 2^(Module.finrank F A.ker)*j := hits_of_image A
      _ = _ := by rw [kerDim]
  have cases4 : FourCases r j := solve_four r j small (by omega) factor
  obtain ⟨k,hk⟩ : ∃ k : Fin 8, k ∉ isolated A := by
    by_contra! all
    have allEight : (isolated A).card = 8 := by rw [Finset.eq_univ_of_forall all]; decide
    change j = 8 at allEight
    omega
  have restRank : Module.finrank F (remainingEval A).range = affDim (keptPoints pts) + 1 :=
    eval_rank (keptPoints pts) ⟨k,hk⟩ (remainingEval A) (fun _ _ => rfl)
  have drop : Module.finrank F (remainingEval A).range + j = Module.finrank F A.range := rank_drop A
  have residual : affDim (keptPoints pts) + j = r := by omega
  refine ⟨cases4, residual, ?_⟩
  rcases cases4 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> omega

#check kernel_finrank
#check rank_drop
#check hits_four_structure
#print axioms kernel_finrank
#print axioms rank_drop
#print axioms hits_four_structure

end
end Binary73.F4Rank62

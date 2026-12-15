import Binary73.Bridge50
import Mathlib.LinearAlgebra.StdBasis
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- Affine evaluations on eight occurrences, which may repeat. The input consists
    of a constant bit followed by a linear functional in a four-dimensional chart. -/
def affineEval (pts : Fin 8 → Word 4) : (F × Module.Dual F (Word 4)) →ₗ[F] Word 8 where
  toFun a := fun i => a.1 + a.2 (pts i)
  map_add' _ _ := by ext; simp [add_add_add_comm]
  map_smul' c a := by ext; simp [mul_add]

abbrev Domain := F × Module.Dual F (Word 4)
local instance : Finite (Module.Dual F (Word 4)) :=
  Finite.of_injective (fun l : Module.Dual F (Word 4) => (l : Word 4 → F)) DFunLike.coe_injective
local instance : Fintype Domain := Fintype.ofFinite _
def unitAt (i : Fin 8) : Word 8 := Pi.single i 1
def isolated (A : Domain →ₗ[F] Word 8) := Finset.univ.filter fun i => unitAt i ∈ A.range
def hits (A : Domain →ₗ[F] Word 8) : Nat :=
  ∑ i ∈ isolated A, (Finset.univ.filter fun x : Domain => A x = unitAt i).card

private theorem dimDomain : Module.finrank F Domain = 5 := by
  simp [Domain,Word,F,Module.finrank_prod]

theorem unit_bound (A : Domain →ₗ[F] Word 8) (one : (fun _ => 1 : Word 8) ∈ A.range) :
    (isolated A).card < Module.finrank F A.range := by
  let J := isolated A
  let g (i : ↥J) := unitAt i.val
  let V := Submodule.span F (Set.range g)
  have li : LinearIndependent F g :=
    (Pi.linearIndependent_single_one (Fin 8) F).comp _ Subtype.val_injective
  have dim : Module.finrank F V = J.card := (finrank_span_eq_card li).trans (Fintype.card_coe _)
  have incl : V ≤ A.range := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (Finset.mem_filter.mp i.property).2)
  have jle : J.card ≤ 5 := by
    have h := Submodule.finrank_mono incl
    have t := LinearMap.finrank_range_add_finrank_ker A
    rw [dimDomain] at t
    omega
  obtain ⟨i,hi⟩ : ∃ i : Fin 8, i ∉ J := by
    by_contra! all
    have eq := Finset.eq_univ_of_forall all
    rw [eq] at jle
    exact (by decide : ¬ (Finset.univ : Finset (Fin 8)).card ≤ 5) jle
  let L : Word 8 →ₗ[F] F := LinearMap.proj i
  have van : V ≤ L.ker := Submodule.span_le.mpr (by
    rintro _ ⟨j,rfl⟩
    have hn : i ≠ j.val := fun h => hi (h ▸ j.property)
    change (Pi.single j.val 1 : Word 8) i = 0
    exact Pi.single_eq_of_ne hn _)
  have strict : V < A.range := lt_of_le_of_ne incl (by
    intro eq
    have h := van (eq.symm ▸ one)
    exact (one_ne_zero : (1:F) ≠ 0) h)
  exact dim ▸ Submodule.finrank_lt_finrank_of_lt strict

theorem singleton_fiber (A : Domain →ₗ[F] Word 8) {i : Fin 8} (hi : i ∈ isolated A) :
    (Finset.univ.filter fun x : Domain => A x = unitAt i).card = 2^(Module.finrank F A.ker) := by
  obtain ⟨z,hz⟩ := (Finset.mem_filter.mp hi).2
  let e : {x : Domain // A x = unitAt i} ≃ A.ker := {
    toFun := fun x => ⟨x.val-z,by change A _ = 0; rw [map_sub,x.property,hz,sub_self]⟩
    invFun := fun k => ⟨k.val+z,by rw [map_add,(show A k.val=0 from k.property),hz,zero_add]⟩
    left_inv := by intro x; ext <;> simp
    right_inv := by intro k; ext <;> simp }
  rw [←Fintype.card_subtype, Fintype.card_congr e, Module.card_eq_pow_finrank (K:=F)]
  rfl

theorem incidence_eq_two (pts : Fin 8 → Word 4) :
    ∃ r j : Nat, r ≤ 4 ∧ j ≤ r ∧ hits (affineEval pts) = 2^(4-r)*j := by
  let A := affineEval pts
  have one : (fun _ => 1 : Word 8) ∈ A.range := ⟨(1,0),by ext; simp [A,affineEval]⟩
  have h := unit_bound A one
  have t := LinearMap.finrank_range_add_finrank_ker A
  rw [dimDomain] at t
  let r := Module.finrank F A.range - 1
  have dr : r ≤ 4 := by dsimp [r]; omega
  have dj : (isolated A).card ≤ r := by dsimp [r]; omega
  have dk : Module.finrank F A.ker = 4-r := by dsimp [r]; omega
  refine ⟨r, (isolated A).card,dr,dj,?_⟩
  unfold hits
  change (∑ i ∈ isolated A, (Finset.univ.filter fun x : Domain => A x = unitAt i).card) = _
  rw [Finset.sum_congr rfl (fun i hi => singleton_fiber A hi)]
  simp [dk,Nat.mul_comm]

theorem no_five_seven {n r j : Nat} (hr : r ≤ 4) (hj : j ≤ r)
    (eq : n = 2^(4-r)*j) : n ≠ 5 ∧ n ≠ 7 := by
  interval_cases r <;> simp_all <;> omega

theorem cuts_ne_five_seven (pts : Fin 8 → Word 4) :
    hits (affineEval pts) ≠ 5 ∧ hits (affineEval pts) ≠ 7 := by
  obtain ⟨r,j,hr,hj,eq⟩ := incidence_eq_two pts
  exact no_five_seven hr hj eq
end
end Binary73.Trunk51

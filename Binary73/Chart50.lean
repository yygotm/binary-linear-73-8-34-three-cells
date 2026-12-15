import Binary73.Geometric49
import Mathlib.LinearAlgebra.Projection
namespace Binary73.Leaf50
open BinaryBasics Binary58 CodeArithmetic EightT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {C : BinaryCode 73} {U Q : Submodule F C}
def D (U Q : Submodule F C) := ((Intrinsic.evalOn (Intrinsic.radical U)).comp Q.subtype).ker

theorem dimensions {d : Nat} (cell : Intrinsic.Cell C U d) (comp : IsCompl U Q) :
    Module.finrank F U = 4 ∧ 3 ≤ Module.finrank F (D U Q) := by
  obtain ⟨V,_,endV,dimV,_⟩ := cell.flag
  have du : Module.finrank F U = 4 := endV ▸ dimV 3
  have tot := Submodule.finrank_add_eq_of_isCompl comp
  have dc : Module.finrank F C = 8 := cell.rank8
  let m := (Intrinsic.evalOn (Intrinsic.radical U)).comp Q.subtype
  have hr : Module.finrank F m.range ≤ 1 := by
    have h := Submodule.finrank_mono (LinearMap.range_comp_le_range _ _ :
      m.range ≤ (Intrinsic.evalOn (Intrinsic.radical U)).range)
    exact h.trans_eq cell.sOne
  have nul := LinearMap.finrank_range_add_finrank_ker (K := F) (V := Q) (V₂ := Module.Dual F (Intrinsic.radical U)) m
  change _ ∧ 3 ≤ Module.finrank F m.ker
  exact ⟨du,by omega⟩

theorem grow {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : Nat} {v : Fin n → V} (h : LinearIndependent F v) (lt : n < Module.finrank F V) :
    ∃ w : Fin (n+1) → V, LinearIndependent F w ∧ ∀ i, w i.castSucc = v i := by
  have ne : Submodule.span F (Set.range v) ≠ ⊤ := by
    intro he
    have hz := finrank_span_eq_card h
    rw [he,finrank_top,Fintype.card_fin] at hz
    omega
  have hex : ∃ x, x ∉ Submodule.span F (Set.range v) := by
    by_contra! h
    exact ne (top_unique fun x _ => h x)
  obtain ⟨x,hx⟩ := hex
  exact ⟨Fin.snoc v x,h.finSnoc hx,fun i => Fin.snoc_castSucc _ _ _⟩

theorem uChart {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (v : V) (nv : v ≠ 0) (dim : Module.finrank F V = 4) :
    ∃ a : Word 4 ≃ₗ[F] V, a (Pi.single 0 1) = v := by
  have h1 : LinearIndependent F (fun _ : Fin 1 => v) := (linearIndependent_unique_iff (v := fun _ : Fin 1 => v) (R := F)).mpr nv
  obtain ⟨r2,h2,b2⟩ := grow h1 (by omega)
  obtain ⟨r3,h3,b3⟩ := grow h2 (by omega)
  obtain ⟨r4,h4,b4⟩ := grow h3 (by omega)
  have sur : Function.Surjective (Fintype.linearCombination F r4) := (span_range_eq_top_iff_surjective_fintypeLinearCombination (R:=F) (v:=r4)).mp
    (h4.span_eq_top_of_card_eq_finrank' (by simpa using dim.symm))
  refine ⟨LinearEquiv.ofBijective (Fintype.linearCombination F r4) ⟨h4.fintypeLinearCombination_injective,sur⟩,?_⟩
  change Fintype.linearCombination F r4 (Pi.single 0 1) = v
  simpa only [Fintype.linearCombination_apply_single,one_smul] using
    (by exact (b4 0).trans ((b3 0).trans (b2 0)) : r4 0 = v)

theorem threeChart {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (f e : V) (hf : f ≠ 0) (he : e ≠ 0) (hne : e ≠ f) (dim : 3 ≤ Module.finrank F V) :
    ∃ b : Fin 3 → V, LinearIndependent F b ∧ b 0 = f ∧ b 1 = e := by
  have hi : LinearIndependent F (![f,e] : Fin 2 → V) := by
    rw [linearIndependent_fin2]
    refine ⟨he,?_⟩
    intro r
    rcases (show r=0 ∨ r=1 from (by decide : ∀ z : F, z=0 ∨ z=1) r) with rfl|rfl
    · simpa using Ne.symm hf
    · simpa using hne
  obtain ⟨b,hb,h⟩ := grow hi (by omega)
  exact ⟨b,hb,h 0,h 1⟩

def early (x : Word 7) : Word 4 := fun i => x (i.castLE (by decide))
def late (x : Word 7) : Word 3 := fun i => x (Fin.natAdd 4 i)
def seven (hc : IsCompl U Q) (a : Word 4 ≃ₗ[F] U) (b : Fin 3 → D U Q) : Word 7 →ₗ[F] C where
  toFun x := U.prodEquivOfIsCompl Q hc (a (early x), ((Fintype.linearCombination F b (late x)).val))
  map_add' x y := by
    rw [←map_add]; apply congrArg; apply Prod.ext
    · exact a.map_add _ _
    · exact congrArg Subtype.val ((Fintype.linearCombination F b).map_add (late x) (late y))
  map_smul' r x := by
    rw [←map_smul]; apply congrArg; apply Prod.ext
    · exact a.map_smul _ _
    · exact congrArg Subtype.val ((Fintype.linearCombination F b).map_smul r (late x))

theorem seven_inj (hc : IsCompl U Q) (a : Word 4 ≃ₗ[F] U) {b : Fin 3 → D U Q} (hb : LinearIndependent F b) :
    Function.Injective (seven hc a b) := by
  intro x y h
  have hp := (U.prodEquivOfIsCompl Q hc).injective h
  have h1 : early x = early y := a.injective (congrArg Prod.fst hp)
  have h2 : late x = late y := hb.fintypeLinearCombination_injective (Subtype.ext (congrArg Prod.snd hp))
  funext i; fin_cases i <;> first | exact congrFun h1 0 | exact congrFun h1 1 | exact congrFun h1 2 | exact congrFun h1 3 | exact congrFun h2 0 | exact congrFun h2 1 | exact congrFun h2 2

theorem seven_first (hc : IsCompl U Q) (a : Word 4 ≃ₗ[F] U) (b : Fin 3 → D U Q) (i : Fin 4) :
    seven hc a b (bits (2^i.val)) = (a (Pi.single i 1)).val := by
  have ar : ∀ i : Fin 4, early (bits (2^i.val)) = Pi.single i 1 ∧ late (bits (2^i.val)) = 0 := by decide
  simp [seven,(ar i).1,(ar i).2]

theorem seven_last (hc : IsCompl U Q) (a : Word 4 ≃ₗ[F] U) (b : Fin 3 → D U Q) (i : Fin 3) :
    seven hc a b (bits (2^(4+i.val))) = (b i).val.val := by
  have ar : ∀ i : Fin 3, early (bits (2^(4+i.val))) = 0 ∧ late (bits (2^(4+i.val))) = Pi.single i 1 := by decide
  simp [seven,(ar i).1,(ar i).2]

theorem seven_span (hc : IsCompl U Q) (a : Word 4 ≃ₗ[F] U) (b : Fin 3 → D U Q) :
    Submodule.span F (Set.range fun i : Fin 4 => seven hc a b (bits (2^i.val))) = U := by
  simp_rw [seven_first]
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Subtype.property _)
  · intro u hu
    obtain ⟨x,hx⟩ := a.surjective ⟨u,hu⟩
    have eq : U.subtype (a x) = u := congrArg Subtype.val hx
    rw [←eq,←BinaryD26.word_eq_sum_single x,map_sum,map_sum]
    apply Submodule.sum_mem
    intro i _
    simp only [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
end
end Binary73.Leaf50
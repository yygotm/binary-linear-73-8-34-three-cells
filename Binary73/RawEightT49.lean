import Binary73.EightT49
import Binary73.Intrinsic

namespace Binary73.EightT
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Forget f and the third D coordinate; retain v and e at their original positions. -/
def includeFive : Word 5 →ₗ[F] Word 7 where
  toFun x := ![x 0,x 1,x 2,x 3,0,x 4,0]
  map_add' _ _ := by funext j; fin_cases j <;> rfl
  map_smul' _ _ := by funext j; fin_cases j <;> rfl
theorem includeFive_injective : Function.Injective includeFive := by
  intro x y h
  have back (w : Word 5) : (![includeFive w 0,includeFive w 1,includeFive w 2,
      includeFive w 3,includeFive w 5] : Word 5) = w := by funext j; fin_cases j <;> rfl
  rw [← back x, ← back y, h]
theorem include_v : includeFive (bits 1) = bits 1 := by funext i; fin_cases i <;> decide
theorem include_e : includeFive (bits 16) = bits 32 := by funext i; fin_cases i <;> decide
def five {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) :=
  C.subtype.comp (G.comp includeFive)

def phaseCode (w : Word 3) : Fin 8 :=
  ⟨(∑ i, (w i).val*2^i.val)%8,Nat.mod_lt _ (by decide)⟩
theorem phase_e : ∀ w : Word 3,
    (bits (phaseCode w).val : Word 3) 1 = w 1 := by decide +kernel
def phase {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) (j : Fin 73) :=
  phaseCode (![ (G (bits 16)).val j,(G (bits 32)).val j,(G (bits 64)).val j] : Word 3)
theorem reads_e {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) (j : Fin 73) :
    (bits (phase G j).val : Word 3) 1 = five G (bits 16) j := by
  rw [show five G (bits 16) = (G (bits 32)).val from congrArg (fun w => (G w).val) include_e]
  exact phase_e _

def fibre {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) (i : Fin 8) :=
  Finset.univ.filter (fun j => kind (column5 (five G) j) = i.castSucc)
def Tplane (p : Fin 8) : Multiset (Fin 8) :=
  {p} + (Finset.univ.filter fun q : Fin 8 => q.val.testBit 1 = p.val.testBit 1).val
/-- Raw T branch: the extra point plus ALL four points of the e-plane through it.
    Mapping the finite set of physical coordinates to phases keeps multiplicities. -/
def AllT {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) : Prop :=
  ∀ i : Fin 8, ∃ p : Fin 8, (fibre G i).val.map (phase G) = Tplane p

theorem plane_card : ∀ p, (Tplane p).card = 5 := by decide +kernel
theorem plane_constant {p q : Fin 8} (h : q ∈ Tplane p) :
    q.val.testBit 1 = p.val.testBit 1 := by
  have small : ∀ p q : Fin 8, q ∈ Tplane p → q.val.testBit 1 = p.val.testBit 1 := by decide +kernel
  exact small p q h

theorem extract_flat {C : BinaryCode 73} {G : Word 7 →ₗ[F] C} (h : AllT G) :
    FiveEach (five G) ∧ ∃ b : Fin 256, Flat (five G) b := by
  classical
  unfold AllT at h
  choose p hp using h
  constructor
  · intro i
    have hi := congrArg Multiset.card (hp i)
    rw [Multiset.card_map,plane_card] at hi
    exact hi
  · let w : Word 8 := fun i => (bits (p i).val : Word 3) 1
    let b := cube.symm w
    have hb : (bits b.val : Word 8) = w := cube.apply_symm_apply w
    refine ⟨b,?_⟩
    change ∀ j, kind (column5 (five G) j) ≠ 8 →
      column5 (five G) j = oddCol b (kind (column5 (five G) j)).val
    intro j hj
    let x := column5 (five G) j
    change kind x ≠ 8 at hj
    let i : Fin 8 := ⟨(kind x).val, by
      have ne : (kind x).val ≠ 8 := fun ht => hj (Fin.ext ht)
      have lt := (kind x).isLt
      omega⟩
    have hi : kind x = i.castSucc := Fin.ext rfl
    have hm : phase G j ∈ Tplane (p i) := by
      rw [← hp i]
      have hjf : j ∈ fibre G i := by
        change j ∈ Finset.univ.filter (fun k => kind (column5 (five G) k) = i.castSucc)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,hi⟩
      exact Multiset.mem_map.mpr ⟨j,hjf,rfl⟩
    have eqe : (bits b.val : Word 8) i = five G (bits 16) j := by
      rw [hb,←reads_e]
      change (if (p i).val.testBit 1 then (1:F) else 0) = (if (phase G j).val.testBit 1 then (1:F) else 0)
      rw [plane_constant hm]
    have heval : bitDot 16 x = ((bits b.val : Word 8) i).val := by
      rw [eqe]
      exact (read_column (five G) 16 j).symm
    have recov : ∀ (t : Fin 256) (y : Fin 32) (i : Fin 8),
        kind y = i.castSucc → bitDot 16 y = ((bits t.val : Word 8) i).val →
        y = oddCol t (kind y).val := by decide +kernel
    exact recov b x i hi heval

/-- On an actual parent code, v lies in K and e annihilates K. -/
theorem no_parent_allT {C : BinaryCode 73} {U : Submodule F C}
    (G : Word 7 →ₗ[F] C) (indep : Function.Injective G)
    (vK : G (bits 1) ∈ Intrinsic.radical U)
    (eD : ∀ k : Intrinsic.radical U, dot (G (bits 32)).val k.val.val = 0)
    (t8 : AllT G) (hd : HasMinDistanceAtLeast C 34) : False := by
  obtain ⟨h5,b,hb⟩ := extract_flat t8
  have pair := eD ⟨G (bits 1),vK⟩
  have hv : five G (bits 1) = (G (bits 1)).val := congrArg (fun w => (G w).val) include_v
  have he : five G (bits 16) = (G (bits 32)).val := congrArg (fun w => (G w).val) include_e
  apply excludes_flat (five G) (Subtype.val_injective.comp (indep.comp includeFive_injective)) h5 hb
  · rw [hv,he]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sum]
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
    change (∑ j, (G (bits 1)).val j * (G (bits 32)).val j) = 0
    simpa only [dot,mul_comm] using pair
  · intro x hx hx0
    obtain ⟨m,rfl⟩ := hx
    exact hd _ (G (includeFive m)).property hx0

#print axioms Binary73.EightT.extract_flat
#print axioms Binary73.EightT.no_parent_allT
end Binary73.EightT

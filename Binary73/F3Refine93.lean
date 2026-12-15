import Binary73.F3TypeOptions93

namespace Binary73.F3Refine93
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F3Support93 F3Std93 F3Cover93 F3Bridge93
open F4Support64 (freq)
open F4Std65 (place place_apply place_linear)
open F4Cover67 (directions origins plane planes lifted chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Rows93 F3Phase93 F3Point93 F3Transport93
open F3Normalize93 F3Diff93 F3Columns93 F3EPairs93 F3SharedCols93 F3TypeOptions93
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



structure RowData where
  counts : Fin 7 → ℕ
  values : List ℕ

abbrev Pools := Fin 7 → List RowData
abbrev Rows := Fin 7 → RowData
abbrev Slot (i : Fin 7) := Fin (typeOptions (smallSize i)).length
abbrev Domains := (i : Fin 7) → Finset (Slot i)
abbrev Picks := (i : Fin 7) → Slot i

/-- t indexes the seven-entry profile. The physical direction is u = t+1. -/
def ordinaryZ : List (Fin 7) := [2,3,4,5,6]

theorem ordinary_order :
    ordinaryZ.map (fun t => t.succ.val) = [3,4,5,6,7] := by decide +kernel

theorem ordinary_ne_one : ∀ t : Fin 7, t ∈ ordinaryZ → t.succ ≠ 1 := by decide +kernel

def Agrees (r : Picks) (t : Fin 7) (x : RowData) : Prop :=
  ∀ i, r i ∈ matchRegion (smallSize i) t (x.counts i)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- The raw sixteen entries and their seven counts use one witness. -/
def physicalRows (c : OptionRows fam P v h o M idx bD ρ γ σ) : Rows :=
  fun t => ⟨fun i => profileOf (ascending (physicalLists c.original.original i)) t,
    List.ofFn (readNat ch (back P M o) σ (bD (bits t.succ.val)))⟩

theorem physical_indexed (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (t : Fin 7) (ht : t ∈ ordinaryZ) :
    smallCountsList (physicalRows c t).values (-1) =
      some (List.ofFn (physicalRows c t).counts) := by
  have eq := c.indexed t
  rw [if_neg (ordinary_ne_one t ht)] at eq
  exact eq

/-- The only interface to the abstract ordinary row generator. The returned
    counts and the very same sixteen entries must occur as one pair. -/
def IncludesReads (c : OptionRows fam P v h o M idx bD ρ γ σ) (pool : Pools) : Prop :=
  ∀ t ∈ ordinaryZ, ∃ ns : Fin 7 → ℕ,
    smallCountsList (physicalRows c t).values (-1) = some (List.ofFn ns) ∧
    RowData.mk ns (physicalRows c t).values ∈ pool t

theorem includes_iff (c : OptionRows fam P v h o M idx bD ρ γ σ) (pool : Pools) :
    IncludesReads c pool ↔ ∀ t ∈ ordinaryZ, physicalRows c t ∈ pool t := by
  constructor
  · intro hp t ht
    obtain ⟨ns,hn,hm⟩ := hp t ht
    have eq : ns = (physicalRows c t).counts :=
      List.ofFn_injective (Option.some.inj (hn.symm.trans (physical_indexed c t ht)))
    rw [eq] at hm
    exact hm
  · intro hp t ht
    exact ⟨(physicalRows c t).counts,physical_indexed c t ht,hp t ht⟩

/-- No row, domain, or fuel is supplied when the candidate numbers are chosen.
    Agreement holds also at the two directions not visited by refine. -/
theorem fixed_picks (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    ∃ r : Picks,
      (∀ i, (typeOptions (smallSize i)).get (r i) = actualProfile ch (back P M o) bD σ i) ∧
      ∀ t, Agrees r t (physicalRows c t) := by
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice c.matched
  refine ⟨r,fun i => (hr i).1,?_⟩
  intro t i
  change r i ∈ matchRegion (smallSize i) t
    (profileOf (ascending (physicalLists c.original.original i)) t)
  rw [ascending_profile, physical_profile c.original i]
  exact (hr i).2 t


#check physical_indexed
#check fixed_picks
#print axioms physical_indexed
#print axioms fixed_picks

end
end Binary73.F3Refine93

import Binary73.Position51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

theorem odd_one (ch : Chart C U) (i : Fin 8) : odd ch.a i (param ch.a 1) = 1 := by
  change odd ch.a i (ch.a (smallWord 1))=1
  rw [show smallWord 1=Pi.single 0 1 by decide,odd_reads]
  exact (by decide : ∀ t : Fin 8, (bits (1+2*t.val) : Word 4) 0=1) i

theorem all_odd (ch : Chart C U) (l : Module.Dual F U) :
    l (param ch.a 1) = 1 ↔ ∃! i : Fin 8, l = odd ch.a i := by
  apply all_eight
  change _ = ch.a (smallWord 1)
  rw [show smallWord 1=Pi.single 0 1 by decide]

theorem enumerate_odd (p : Parent C U) (ch : Chart C U) :
    ∃ sites : Fin 8 → Sites, ∀ i, Finset.univ.map (sites i)=block (odd ch.a i) := by
  choose sites exactSites using fun i : Fin 8 => sites_of_card (odd_card p ch _ (odd_one ch i))
  exact ⟨sites,exactSites⟩

structure Family (pos : Position C U) (ch : Chart C U) where
  sites : Fin 8 → Sites
  blocks : ∀ i, Finset.univ.map (sites i) = block (odd ch.a i)
  phases : ∀ i, Function.Injective (fun j => atU (U:=pos.Q) (sites i j))
  tag : Fin 8 → Kind
  exactClass : ∀ i k, belongs (U:=U) (sites i) pos.e pos.f k ↔ tag i = k

theorem family_exists (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) (ch : Chart C U) :
    Nonempty (Family pos ch) := by
  have p := (cell_iff.mp cell).1
  obtain ⟨sites,blocks⟩ := enumerate_odd p ch
  have en : pos.e ≠ 0 := by intro eq; have h := pos.eight; rw [eq] at h; simp [outer] at h
  have unique (i : Fin 8) := partition_sites (sites i) pos.e pos.f pos.eD pos.fD en pos.fn pos.ne
    (dimensions cell pos.comp).2 (physical_bounds p ch pos _ (odd_one ch i) _ (blocks i))
  let tag (i : Fin 8) := (unique i).choose
  refine ⟨⟨sites,blocks,(fun i => distinct_phases heavy p pos ch _ (odd_one ch i) _ (blocks i)),tag,?_⟩⟩
  intro i k
  exact ⟨fun hk => ((unique i).choose_spec.2 k hk).symm,fun eq => eq ▸ (unique i).choose_spec.1⟩

def tally (tag : Fin 8 → Kind) (k : Kind) := (Finset.univ.filter (fun i => tag i = k)).card
theorem tally_eight (tag : Fin 8 → Kind) :
    tally tag .F + tally tag .E + tally tag .T = 8 := by
  have h := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=tag) (fun _ _ => Finset.mem_univ _)
  have kinds : (Finset.univ : Finset Kind) = {.F,.E,.T} := by decide
  rw [kinds] at h
  simpa [tally,Nat.add_assoc] using h.symm

/-- A count triple with no bound or exclusion in the definition. -/
def AtLeaf (pos : Position C U) (nF nE nT : Nat) : Prop :=
  ∃ (ch : Chart C U) (fam : Family pos ch),
    tally fam.tag .F = nF ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT

theorem tessellate (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ∃ nF nE nT, nF+nE+nT=8 ∧ AtLeaf pos nF nE nT := by
  obtain ⟨ch⟩ := chart_exists (cell_iff.mp cell).1
  obtain ⟨fam⟩ := family_exists heavy cell pos ch
  exact ⟨_,_,_,tally_eight fam.tag,ch,fam,rfl,rfl,rfl⟩

theorem leaf008_to_branch (pos : Position C U) (h : AtLeaf pos 0 0 8) : Nonempty (Branch C U) := by
  obtain ⟨ch,fam,_,_,ht⟩ := h
  have all : Finset.univ.filter (fun i => fam.tag i = .T) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by change 8 ≤ tally fam.tag .T; omega)
  refine ⟨⟨pos.Q,pos.comp,param ch.a 1,ch.w 1,pos.e,pos.f,pos.eight,pos.eD,pos.fD,pos.fn,pos.ne,pos.zeroSet,?_⟩⟩
  intro l hl
  obtain ⟨i,rfl,_⟩ := (all_odd ch l).mp hl
  exact ⟨fam.sites i,fam.blocks i,fam.phases i,(fam.exactClass i .T).mpr
    ((Finset.mem_filter.mp (all.symm ▸ Finset.mem_univ i : i ∈ _)).2)⟩
end
end Binary73.Trunk51

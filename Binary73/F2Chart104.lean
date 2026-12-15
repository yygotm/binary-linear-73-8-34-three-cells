import Binary73.F2Chart100

namespace Binary73.F2E5
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E1 (Shape Stable)

/-- The singleton of the third colour is T.  Only its location enters the chart. -/
def pattern (r s t : Fin 8) : Kind :=
  if t = 0 ∨ t = r then .F else if t = s then .T else .E

theorem marked (tag : Fin 8 → Kind) (two : tally tag .F = 2) (one : tally tag .T = 1) :
    ∃ i j k : Fin 8, i < j ∧ k ≠ i ∧ k ≠ j ∧
      (∀ t, tag t = .F ↔ t = i ∨ t = j) ∧ (∀ t, tag t = .T ↔ t = k) := by
  unfold tally at two one
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp two
  obtain ⟨k,ek⟩ := Finset.card_eq_one.mp one
  have ef (t : Fin 8) : tag t = .F ↔ t = u ∨ t = v := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = .F) ↔ t = u ∨ t = v := by
      rw [eq,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  have et (t : Fin 8) : tag t = .T ↔ t = k := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = .T) ↔ t = k := by
      rw [ek,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  have h : ¬ (k = u ∨ k = v) := by
    intro a
    have eq' := ((ef k).mpr a).symm.trans ((et k).mpr rfl)
    cases eq'
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨u,v,k,lt,fun z => h (.inl z),fun z => h (.inr z),ef,et⟩
  · exact ⟨v,u,k,lt,fun z => h (.inr z),fun z => h (.inl z),fun t => (ef t).trans or_comm,et⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

theorem charts (p : Parent C U) (fam : Family pos ch)
    (two : tally fam.tag .F = 2) (one : tally fam.tag .T = 1) :
    ∃ (r s : Fin 8) (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8),
      Shape r s ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern r s t := by
  obtain ⟨i,j,k,lt,ki,kj,hF,hT⟩ := marked fam.tag two one
  let c : Binary73.F2E1.Recipe := Binary73.F2E1.pick i j k
  have ok : Binary73.F2E1.Law i j k c := Binary73.F2E1.book_checked i j k lt ki kj
  obtain ⟨G,st,readG⟩ := Binary73.F2E1.realize p ch ok
  obtain ⟨idx,dual⟩ := odd_equiv G st.fixes
  obtain ⟨shape,_,_,_,_,_,hf,he⟩ := ok
  refine ⟨c.1,c.2.1,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = c.1 := by
    rw [hF]
    rcases hf with ⟨hi,hj⟩|⟨hj,hi⟩
    · rw [← Binary73.F2E1.recover_index dual readG hi,← Binary73.F2E1.recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← Binary73.F2E1.recover_index dual readG hi,← Binary73.F2E1.recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  have et : fam.tag (idx t) = .T ↔ t = c.2.1 := by
    rw [hT,← Binary73.F2E1.recover_index dual readG he,idx.injective.eq_iff]
  unfold pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact et.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | T => exact (b (et.mp eq)).elim
    | E => rfl


#check marked
#check charts
#print axioms marked
#print axioms charts

end
end Binary73.F2E5

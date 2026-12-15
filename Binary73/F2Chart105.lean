import Binary73.F2Chart101

namespace Binary73.F2E4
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

/-- In this chart the second unordered pair consists of the two T sites. -/
def pattern (r s h t : Fin 8) : Kind :=
  if t = 0 ∨ t = r then .F else if t = s ∨ t = h then .T else .E

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

theorem charts (p : Parent C U) (fam : Family pos ch)
    (two : tally fam.tag .F = 2) (ttwo : tally fam.tag .T = 2) :
    ∃ (r s h : Fin 8) (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8),
      Binary73.F2E2.Shape r s h ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern r s h t := by
  obtain ⟨i,j,ij,hF⟩ := Binary73.F2E2.ordered_pair fam.tag .F two
  obtain ⟨k,l,kl,hT⟩ := Binary73.F2E2.ordered_pair fam.tag .T ttwo
  have dis (x : Fin 8) (hx : x = k ∨ x = l) : ¬(x = i ∨ x = j) := by
    intro a
    have eq := ((hF x).mpr a).symm.trans ((hT x).mpr hx)
    cases eq
  have dk := dis k (.inl rfl)
  have dl := dis l (.inr rfl)
  let c : Binary73.F2E2.Recipe := Binary73.F2E2.pick i j k l
  have ok : Binary73.F2E2.Law i j k l c := Binary73.F2E2.book_checked i j k l ij kl
    (fun e => dk (.inl e)) (fun e => dk (.inr e)) (fun e => dl (.inl e)) (fun e => dl (.inr e))
  obtain ⟨G,st,readG⟩ := Binary73.F2E2.realize p ch ok
  obtain ⟨idx,dual⟩ := odd_equiv G st.fixes
  obtain ⟨shape,_,_,_,_,_,hf,he⟩ := ok
  refine ⟨c.1,c.2.1,c.2.2.1,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = c.1 := by
    rw [hF]
    rcases hf with ⟨hi,hj⟩|⟨hj,hi⟩
    · rw [← Binary73.F2E1.recover_index dual readG hi,← Binary73.F2E1.recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← Binary73.F2E1.recover_index dual readG hi,← Binary73.F2E1.recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  have et : fam.tag (idx t) = .T ↔ t = c.2.1 ∨ t = c.2.2.1 := by
    rw [hT]
    rcases he with ⟨hk,hl⟩|⟨hl,hk⟩
    · rw [← Binary73.F2E1.recover_index dual readG hk,← Binary73.F2E1.recover_index dual readG hl,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← Binary73.F2E1.recover_index dual readG hk,← Binary73.F2E1.recover_index dual readG hl,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  unfold pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact et.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | T => exact (b (et.mp eq)).elim
    | E => rfl



#check charts
#print axioms charts

end
end Binary73.F2E4

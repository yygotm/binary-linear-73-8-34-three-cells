import BinaryBasics.Basic
import Binary58.Geometry
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Chart50
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.PairMoment51
import Binary73.F1Book114
import Binary73.F1Row107
import Binary73.F2Chart100
import Binary73.F2Gauge100
import Binary73.F2Rows100
import Binary73.F2Cover100
import Binary73.F2Rows101
import Binary73.F2Frame101
import Binary73.Partition51
import Binary73.Rows51
import Binary73.F2Rows102
import Binary73.F2Chart103
import Binary73.F3Phase93
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.F3Diff93
import Binary73.F3Columns93
import Binary73.F3Refine93
import Binary73.F4Bridge68
import Binary73.Profile52

namespace Binary73.F1E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- The three positions now denote T. The remaining nonzero positions are E. -/
def pattern (s h w t : Fin 8) : Binary73.Trunk51.Kind :=
  if t = 0 ∨ t = (0 : Fin 8) then .F else if t = s ∨ t = h ∨ t = w then .T else .E

theorem ordered_T (tag : Fin 8 → Binary73.Trunk51.Kind) (three : Binary73.Trunk51.tally tag .T = 3) :
    ∃ k l d : Fin 8, k < l ∧ l < d ∧ ∀ t, tag t = .T ↔ t = k ∨ t = l ∨ t = d := by
  unfold Binary73.Trunk51.tally at three
  obtain ⟨u,v,w,uv,uw,vw,eq⟩ := Finset.card_eq_three.mp three
  have he (t : Fin 8) : tag t = .T ↔ t = u ∨ t = v ∨ t = w := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = .T) ↔ t = u ∨ t = v ∨ t = w := by
      rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  rcases lt_or_gt_of_ne uv with h|h
  · rcases lt_or_gt_of_ne vw with a|a
    · exact ⟨u,v,w,h,a,he⟩
    rcases lt_or_gt_of_ne uw with b|b
    · refine ⟨u,w,v,b,a,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
    · refine ⟨w,u,v,b,h,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
  · rcases lt_or_gt_of_ne uw with a|a
    · refine ⟨v,u,w,h,a,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
    rcases lt_or_gt_of_ne vw with b|b
    · refine ⟨v,w,u,b,a,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
    · refine ⟨w,v,u,b,h,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C} {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem charts (p : Binary73.Trunk51.Parent C U) (fam : Binary73.Trunk51.Family pos ch)
    (one : Binary73.Trunk51.tally fam.tag .F = 1) (three : Binary73.Trunk51.tally fam.tag .T = 3) :
    ∃ (s h w : Fin 8) (G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4) (idx : Fin 8 ≃ Fin 8),
      (s,h,w) ∈ Binary73.F1E3.triples ∧ Binary73.F2E1.Stable ch G ∧ (∀ t, Binary73.F3Phase93.DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern s h w t := by
  obtain ⟨i,hF⟩ := Binary73.F1E1.sole fam.tag .F one
  obtain ⟨k,l,d,kl,ld,hT⟩ := ordered_T fam.tag three
  have dis (x : Fin 8) (hx : x = k ∨ x = l ∨ x = d) : x ≠ i := by
    intro eq
    have bad := ((hF x).mpr eq).symm.trans ((hT x).mpr hx)
    cases bad
  let c := Binary73.F1E3.recipe i k l d
  have ok : Binary73.F1E3.Law i k l d c := Binary73.F1E3.book_checked i k l d kl ld
    (dis k (.inl rfl)) (dis l (.inr (.inl rfl))) (dis d (.inr (.inr rfl)))
  obtain ⟨shape,law,pull,he⟩ := ok
  obtain ⟨G,st,readG⟩ := Binary73.F2E6.realize p ch law
  obtain ⟨idx,dual⟩ := Binary73.F3Phase93.odd_equiv G st.fixes
  have hi : idx 0 = i := Binary73.F2E1.recover_index (n := c.2.2) dual readG pull
  refine ⟨c.1.1,c.1.2.1,c.1.2.2,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = (0 : Fin 8) := by
    rw [hF, ← hi, idx.injective.eq_iff, or_self]
  have et : fam.tag (idx t) = .T ↔ t = c.1.1 ∨ t = c.1.2.1 ∨ t = c.1.2.2 := by
    rw [hT]
    unfold Binary73.F1E3.Moves at he
    rcases he with ⟨hk,hl,hd⟩|⟨hk,hd,hl⟩|⟨hl,hk,hd⟩|⟨hl,hd,hk⟩|⟨hd,hk,hl⟩|⟨hd,hl,hk⟩
    all_goals
      rw [← Binary73.F2E1.recover_index (n := c.2.2) dual readG hk,
        ← Binary73.F2E1.recover_index (n := c.2.2) dual readG hl,
        ← Binary73.F2E1.recover_index (n := c.2.2) dual readG hd,
        idx.injective.eq_iff,idx.injective.eq_iff,idx.injective.eq_iff] <;>
          simp only [or_assoc, or_left_comm, or_comm]
  unfold pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact et.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | T => exact (b (et.mp eq)).elim
    | E => rfl

end

#check Binary73.F1E4.pattern
#check Binary73.F1E4.ordered_T
#check Binary73.F1E4.charts

#print axioms Binary73.F1E4.pattern
#print axioms Binary73.F1E4.ordered_T
#print axioms Binary73.F1E4.charts

end Binary73.F1E4

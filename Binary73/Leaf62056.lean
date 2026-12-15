import Binary73.Global62056
import Binary73.Rows62056

namespace Binary73.Leaf62056
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open Leaf80054 (shifted)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- Three distinct unordered row pairs contribute 6, 2 and 2 on the k scale. -/
theorem local_ten {pos : Position C U} {ch : Chart C U} (cell : Intrinsic.Cell C U 34)
    (fam : Family pos ch) (six : tally fam.tag .F=6) (noneT : tally fam.tag .T=0)
    (a : Label) (pk : F6.Peak fam a) : 10 ≤ pairPi (shifted pos ch a) := by
  obtain ⟨b⟩ := packing_exists cell pos
  have each (z : pos.Q) (hz : z∈b.leaders) :
      2+(if z=pos.e then (4:ℤ) else 0) ≤ rowSum ch z (shifted pos ch a) := by
    have h := row_lower (cell_iff.mp cell).1 fam six noneT a pk b z hz
    by_cases ze : z=pos.e <;> simpa [ze] using h
  have lower := Finset.sum_le_sum (s:=b.leaders) each
  rw [Finset.sum_add_distrib,Finset.sum_const,b.three] at lower
  simp only [Finset.sum_ite_eq',b.special,ite_true] at lower
  have up := packing_le_pi ch a b
  norm_num at lower
  omega

/-- Leaf (6,2,0) only. The same chart, family, peak label and word are used
    on the two sides. Heavy71 is an explicit hypothesis (proved in Heavy71C). -/
theorem excludes_leaf620 (heavy : Heavy71) (cell : Intrinsic.Cell C U 34)
    (pos : Position C U) : ¬ AtLeaf pos 6 2 0 := by
  intro leaf
  obtain ⟨ch,fam,six,_,noneT,a,pk⟩ := F6.peak_of_leaf heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have lo := local_ten cell fam six noneT a pk
  have hi := global_nine heavy p (full_parent p pos.e pos.eight) (shifted pos ch a) pk.2.1
  omega

#check excludes_leaf620
#print axioms pi_at_pivot
#print axioms raw_correction
#print axioms packing_exists
#print axioms physical_packing
#print axioms packing_le_pi
#print axioms row_lower
#print axioms local_ten
#print axioms tau_bound
#print axioms tau_on_rad
#print axioms pi_identity
#print axioms global_nine
#print axioms excludes_leaf620

end
end Binary73.Leaf62056

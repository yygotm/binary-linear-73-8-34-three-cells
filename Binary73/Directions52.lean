import Binary73.Section52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

/-- All directions are read on the actual hyperplane and the same outside
    coset.  r may lie in K or in e+K. No flip is a numerical input. -/
theorem paired_directions (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) (ch : Chart C U) :
    ∃ (y : Q) (k0 : Label), y∉D U Q ∧ k0≠0 ∧ k0.val<4 ∧
      (∀ i : Label,i.val<4 → (dot y.val.val (param ch.a i).val.val=1 ↔ i≠0 ∧ i≠k0)) ∧
      ∀ (i : Label),i.val<4 → ∀ b : Bool,let r := (param ch.a i).val+(if b then e.val else 0)
        ∀ (hr : r∈sectionH U),dot y.val.val r.val=1 → ∀ c : sectionH U,
        let v (x : sectionH U) := surplus (y.val+x.val)
        1024 ≤ ∑ x,v x*(v (x+c)+v (x+c+⟨r,hr⟩)) := by
  let p := (cell_iff.mp cell).1
  obtain ⟨y,yd⟩ := outside_exists p h cell.sOne
  obtain ⟨k0,kn,kl,pattern⟩ := flip_pattern p ch h y yd
  refine ⟨y,k0,yd,kn,kl,fun i hi => (pattern i hi).1,?_⟩
  intro i hi b r hr pair c
  let k := param ch.a i
  have kr := (chart_radical p ch i).mpr hi
  have eQ := (qzero p e.val).mpr ((h.zeros _ h.mem).mpr (Or.inr rfl))
  have kQ : qbit k.val.val=0 := by
    change ((wt (param ch.a i).val.val/2:Nat):F)=0
    rw [ch.w]
    exact (by decide : ∀ j : Label,j.val<4 → ((wtLabel j/2:Nat):F)=0) i hi
  have ke : dot k.val.val e.val.val=0 :=
    (dot_comm _ _).trans (DFunLike.congr_fun (h.aligned _ h.mem) k)
  have orthK (x : sectionH U) : dot x.val.val k.val.val=0 :=
    DFunLike.congr_fun (show Intrinsic.evalOn (Intrinsic.radical U) x.val=0 from x.property)
      (⟨k.val,kr⟩:Intrinsic.radical U)
  have orth (x : sectionH U) : dot x.val.val r.val=0 := by
    cases b
    · simpa [r,k] using orthK x
    · change dot x.val.val (k.val.val+e.val.val)=0
      rw [dot_add_right,orthK,e_orthogonal p h,add_zero]
  have q : qbit r.val=0 := by
    cases b
    · simpa [r,k] using kQ
    · change qbit (k.val.val+e.val.val)=0
      rw [qbit_add p k.val e.val,kQ,eQ,ke]; decide
  exact physical_flip_bound p (sectionH U) (section_size cell) (section_full p h) y.val yd
    ⟨r,hr⟩ c orth (by change qbit r.val+dot y.val.val r.val=1; rw [q,zero_add,pair])
end
end Binary73.Coincident52

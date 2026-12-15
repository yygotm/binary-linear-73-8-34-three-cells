import Binary73.Coverage51
import Binary73.Delta51
import Binary73.Outer51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}

/-- Before the exceptional e cases are excluded, they are explicit alternatives;
    the same normalized complement and the same distinguished words are used. -/
def Exceptional (U Q : Submodule F C) (e f : Q) : Prop := e ∉ D U Q ∨ e=f

theorem parent_reduction (heavy : Heavy71) (p : Parent C U) :
    Intrinsic.sIndex U=0 ∨
    (Intrinsic.sIndex U=1 ∧ ∃ (Q : Submodule F C) (e f : Q),
      IsCompl U Q ∧ Aligned U Q ∧ (∀ z : Q, outer U z.val=8 ↔ z=e) ∧ f≠0 ∧ f ∈ D U Q ∧
      (∀ z ∈ D U Q, wt z.val.val%4=0 ↔ z=0 ∨ z=f) ∧
      (Exceptional U Q e f ∨ ∃ (pos : Position C U) (k : Fin 9 × Fin 9),
        pos.Q=Q ∧ HEq pos.e e ∧ HEq pos.f f ∧ k∈allowed ∧
        AtLeaf pos k.1.val (8-k.1.val-k.2.val) k.2.val)) := by
  rcases s_cases p with h|h|h
  · exact Or.inl h
  · obtain ⟨ch⟩ := chart_exists p
    obtain ⟨Q,hc,align⟩ := aligned_exists p ch
    obtain ⟨e,he,eu⟩ := distinguished_e p ch hc
    obtain ⟨f,fn,fd,hz⟩ := distinguished_f p ch hc align h
    refine Or.inr ⟨h,Q,e,f,hc,align,(fun z => ⟨eu z,fun eq => eq ▸ he⟩),fn,fd,hz,?_⟩
    by_cases ed : e ∈ D U Q
    · by_cases eq : e=f
      · exact Or.inl (Or.inr eq)
      · let pos : Position C U := ⟨Q,hc,align,e,f,he,ed,fd,fn,eq,hz⟩
        obtain ⟨k,hk,hL⟩ := covers39 heavy (cell_iff.mpr ⟨p,h⟩) pos
        exact Or.inr ⟨pos,k,rfl,HEq.rfl,HEq.rfl,hk,hL⟩
    · exact Or.inl (Or.inl ed)
  · exact False.elim (s_ne_two p h)

/-- These hypotheses are separate branches of the case analysis, not extra fields in a leaf. -/
def ExceptionalExclusion : Prop := ∀ (C : BinaryCode 73) (U Q : Submodule F C),
  Intrinsic.Cell C U 34 → IsCompl U Q → Aligned U Q → ∀ e f : Q, outer U e.val=8 → f≠0 → f∈D U Q →
  (∀ z∈D U Q, wt z.val.val%4=0 ↔ z=0 ∨ z=f) → Exceptional U Q e f → False
def ZeroExclusion : Prop := ∀ (C : BinaryCode 73) (U : Submodule F C), Parent C U → Intrinsic.sIndex U≠0

theorem coverage_from_exclusions (s0 : ZeroExclusion) (exception : ExceptionalExclusion) : ParentCoverage := by
  intro heavy C U p
  rcases parent_reduction heavy p with h|⟨h,Q,e,f,hc,ha,he,fn,fd,hf,ex|⟨pos,k,_,_,_,hk,leaf⟩⟩
  · exact False.elim (s0 C U p h)
  · exact False.elim (exception C U Q (cell_iff.mpr ⟨p,h⟩) hc ha e f ((he e).mpr rfl) fn fd hf ex)
  · exact ⟨pos,k,h,hk,leaf⟩
end
end Binary73.Trunk51

import Binary73.Global62056

namespace Binary73.F6Upper57
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 Coincident52
open Leaf80054 (shifted)
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- Actual coordinate indices, with multiplicities of restrictions retained. -/
def J (pos : Position C U) : Finset (Fin 73) :=
  (Intrinsic.support U)ᶜ.filter (fun j => pos.f.val.val j=0)

theorem outer_kills_U {j : Fin 73} (hj : j∈(Intrinsic.support U)ᶜ) (u : U) :
    u.val.val j=0 := by
  by_contra h
  exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,h⟩)

theorem e_bit (p : Parent C U) (pos : Position C U) {j : Fin 73}
    (hj : j∈(Intrinsic.support U)ᶜ) : pos.e.val.val j=1 := by
  let S := (Intrinsic.support U)ᶜ
  have all : S.filter (fun i => pos.e.val.val i≠0)=S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      change (Intrinsic.support U)ᶜ.card ≤ outer U pos.e.val
      rw [support_size p,pos.eight])
  have mem : j∈S.filter (fun i => pos.e.val.val i≠0) := all.symm ▸ hj
  exact (by decide : ∀ b : F,b≠0 → b=1) _ (Finset.mem_filter.mp mem).2

theorem card_J (p : Parent C U) (ch : Chart C U) (pos : Position C U) :
    (J pos).card=4 := by
  have four := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  have part : (J pos).card+outer U pos.f.val=(Intrinsic.support U)ᶜ.card := by
    unfold J outer
    rw [Finset.card_filter_add_card_filter_not]
  rw [support_size p,four] at part
  omega

theorem shifted_zero_on_J (pos : Position C U) (ch : Chart C U) (a : Label) {j : Fin 73}
    (hj : j∈J pos) : (shifted pos ch a).val j=0 := by
  obtain ⟨out,fz⟩ := Finset.mem_filter.mp hj
  change pos.f.val.val j+(param ch.a a).val.val j=0
  rw [fz,outer_kills_U out,add_zero]

end
end Binary73.F6Upper57

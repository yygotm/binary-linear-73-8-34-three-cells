import Binary73.Types

namespace Binary73.Intrinsic
open Binary73 BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators Classical

noncomputable def support {C : BinaryCode 73} (U : Submodule F C) : Finset (Fin 73) :=
  Finset.univ.filter fun j => ∃ u : U, u.val.val j ≠ 0

def FlagEnd01 (C : BinaryCode 73) (U : Submodule F C) : Prop :=
  ∃ V : Fin 4 → Submodule F C, Monotone V ∧ V 3 = U ∧
    (∀ i, Module.finrank F (V i) = i.val+1) ∧
    ∀ i, (support (V i)).card = (![34,51,60,65] : Fin 4 → Nat) i

noncomputable def subCount {C : BinaryCode 73} (U : Submodule F C) (t : Nat) : Nat :=
  (Finset.univ.filter fun u : U => wt u.val.val = t).card
def TypeA {C : BinaryCode 73} (U : Submodule F C) : Prop :=
  subCount U 34 = 12 ∧ subCount U 36 = 2 ∧ subCount U 40 = 1

def NoOuterThree {C : BinaryCode 73} (U : Submodule F C) : Prop :=
  ∀ x : C, ((support U)ᶜ.filter fun j => x.val j ≠ 0).card ≠ 3

noncomputable def delta (C : BinaryCode 73) : Nat :=
  (Finset.univ.filter fun x : C => wt x.val % 4 = 0).card

def evalOn {C : BinaryCode 73} (V : Submodule F C) : C →ₗ[F] Module.Dual F V where
  toFun x := {
    toFun := fun v => dot x.val v.val.val
    map_add' := fun a b => dot_add_right _ _ _
    map_smul' := by
      intro r v
      rcases (show ∀ r : F, r=0 ∨ r=1 by decide) r with rfl|rfl <;> simp [dot] }
  map_add' x y := by ext v; exact dot_add_left _ _ _
  map_smul' r x := by
    ext v
    rcases (show ∀ r : F, r=0 ∨ r=1 by decide) r with rfl|rfl <;> simp [dot]

def radical {C : BinaryCode 73} (U : Submodule F C) : Submodule F C := U ⊓ (evalOn U).ker
noncomputable def sIndex {C : BinaryCode 73} (U : Submodule F C) : Nat :=
  Module.finrank F (evalOn (radical U)).range

structure Cell (C : BinaryCode 73) (U : Submodule F C) (d : Nat) : Prop where
  rank8 : rank C = 8
  even : EvenCode C
  flag : FlagEnd01 C U
  typeA : TypeA U
  outside : NoOuterThree U
  delta144 : delta C = 144
  sOne : sIndex U = 1
  distance : HasMinDistanceAtLeast C d

def Goal : Prop := ∀ C U, Cell C U 34 → False
end Binary73.Intrinsic

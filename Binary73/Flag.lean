import Binary73.Types

namespace Binary73
open BinaryBasics Binary58 CodeArithmetic

/-- U is retained as an actual submodule of the parent. Rows 0..3 span U;
the prefix order inside CellAt is 4,8,2,1. -/
def flagEnd (g : Encoder) : Submodule F (Word 73) :=
  Submodule.span F (Set.range fun i : Fin 4 => g (bits (2^i.val)))
def CellOn (C : BinaryCode 73) (U : Submodule F C) (d : Nat) : Prop :=
  ∃ g : Encoder, g.range = C ∧ U = (flagEnd g).comap C.subtype ∧ CellAt g d

def CellStatement : Prop := ∀ (C : BinaryCode 73) (U : Submodule F C), CellOn C U 34 → False

theorem representation_iff : CellStatement ↔ CellS1Statement := by
  constructor
  · intro h g hg
    exact h g.range ((flagEnd g).comap g.range.subtype) ⟨g,rfl,rfl,hg⟩
  · rintro h C U ⟨g,_,_,hg⟩
    exact h g hg

theorem cell_rank {C : BinaryCode 73} {U : Submodule F C} {d : Nat}
    (h : CellOn C U d) : rank C = 8 := by
  obtain ⟨g,rfl,_,hg⟩ := h
  exact (LinearMap.finrank_range_of_inj hg.injective).trans (by simp [Word,F])

theorem cell_even {C : BinaryCode 73} {U : Submodule F C} {d : Nat}
    (h : CellOn C U d) : EvenCode C := by
  obtain ⟨g,rfl,_,hg⟩ := h
  rintro ⟨_,x,rfl⟩
  obtain ⟨a,rfl⟩ := cube.surjective x
  exact hg.even a

theorem cell_distance {C : BinaryCode 73} {U : Submodule F C} {d : Nat}
    (h : CellOn C U d) : HasMinDistanceAtLeast C d := by
  obtain ⟨g,rfl,_,hg⟩ := h
  exact hg.distance
/-- The Boolean used to count the image on the radical is precisely the parity
of the coordinate overlap of the two actual codewords. -/
theorem polBit_actual (g : Encoder) (a b : Fin 256) :
    polBit (weights g) a b =
      (overlap (g (cube a)) (g (cube b)) % 2 == 1) := by
  have h := weight_add (g (cube a)) (g (cube b))
  have addW : weights g (a ^^^ b) = hammingNorm (g (cube a) + g (cube b)) := by
    unfold weights
    rw [cube_xor, map_add]
  have half : (weights g a + weights g b - weights g (a ^^^ b)) / 2 =
      overlap (g (cube a)) (g (cube b)) := by
    rw [addW]
    change (hammingNorm (g (cube a)) + hammingNorm (g (cube b)) - _) / 2 = _
    omega
  unfold polBit
  rw [half]

end Binary73

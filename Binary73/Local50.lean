import Binary73.Geometric49
namespace Binary73.Leaf50
open BinaryBasics Binary58 CodeArithmetic EightT
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def ones (x : Fin 5 → F) : Nat := (List.ofFn x).countP (· == 1)
def balanced (x : Fin 5 → F) : Prop := ones x = 2 ∨ ones x = 3
instance (x : Fin 5 → F) : Decidable (balanced x) := inferInstanceAs (Decidable (_ ∨ _))

def compressed (a c : F) : Fin 4 := ⟨(a.val + 2*c.val)%4, Nat.mod_lt _ (by decide)⟩
def expanded (s : Fin 4) (b : F) : Fin 8 := phaseCode (![ (bits s.val : Word 2) 0,b,(bits s.val : Word 2) 1] : Word 3)
private theorem compression : ∀ a c : F, (bits (compressed a c).val : Word 2) 0 = a ∧
    (bits (compressed a c).val : Word 2) 1 = c := by decide +kernel
private theorem small : ∀ (s : Fin 5 → Fin 4) (b : F),
    balanced (fun j => (bits (s j).val : Word 2) 0) →
    balanced (fun j => (bits (s j).val : Word 2) 1) →
    balanced (fun j => (bits (s j).val : Word 2) 0 + (bits (s j).val : Word 2) 1) →
    ∃ p : Fin 8, (List.ofFn (fun j => expanded (s j) b) : Multiset (Fin 8)) = Tplane p := by
  decide +kernel

theorem restrict_phase (a b c : Fin 5 → F) (constant : ∀ j, b j = b 0)
    (h1 : balanced a) (h2 : balanced c) (h3 : balanced (fun j => a j + c j)) :
    ∃ p : Fin 8, (List.ofFn (fun j => phaseCode (![a j,b j,c j] : Word 3)) : Multiset (Fin 8)) = Tplane p := by
  let s := fun j => compressed (a j) (c j)
  have r1 (j) : (bits (s j).val : Word 2) 0 = a j := (compression _ _).1
  have r2 (j) : (bits (s j).val : Word 2) 1 = c j := (compression _ _).2
  obtain ⟨p,hp⟩ := small s (b 0) (by simpa only [r1] using h1)
    (by simpa only [r2] using h2) (by simpa only [r1,r2] using h3)
  refine ⟨p,?_⟩
  convert hp using 2
  congr 1
  funext j
  simp only [expanded,r1,r2,constant j]

theorem ones_uniform (x : Fin 5 → F) :
    (ones x = 0 ∨ ones x = 5) ↔ ∀ j, x j = x 0 := by
  exact (by decide +kernel : ∀ y : Fin 5 → F, (ones y = 0 ∨ ones y = 5) ↔ ∀ j, y j = y 0) x

theorem is_balanced {x : Fin 5 → F} (notConst : ¬∀ j, x j = x 0)
    (h1 : ones x ≠ 1) (h4 : ones x ≠ 4) : balanced x := by
  have h := mt (ones_uniform x).mp notConst
  have le : ones x ≤ 5 := (by decide +kernel : ∀ y : Fin 5 → F, ones y ≤ 5) x
  unfold balanced
  omega
end Binary73.Leaf50
import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysA116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots60 : ∀ s : Fin 7, test q60 (Binary73.F2E2.boxFor q60) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots61 : ∀ s : Fin 7, test q61 (Binary73.F2E2.boxFor q61) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots62 : ∀ s : Fin 7, test q62 (Binary73.F2E2.boxFor q62) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots63 : ∀ s : Fin 7, test q63 (Binary73.F2E2.boxFor q63) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots64 : ∀ s : Fin 7, test q64 (Binary73.F2E2.boxFor q64) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots65 : ∀ s : Fin 7, test q65 (Binary73.F2E2.boxFor q65) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots66 : ∀ s : Fin 7, test q66 (Binary73.F2E2.boxFor q66) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots67 : ∀ s : Fin 7, test q67 (Binary73.F2E2.boxFor q67) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots68 : ∀ s : Fin 7, test q68 (Binary73.F2E2.boxFor q68) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots69 : ∀ s : Fin 7, test q69 (Binary73.F2E2.boxFor q69) s
    ((![(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass6 (q : Binary73.F2E2.Key) (hq : q ∈ block6) : Pass q := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots60 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots61 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots62 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots63 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots64 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots65 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots66 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots67 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots68 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots69 s⟩))

#check Binary73.F1E5.roots60
#check Binary73.F1E5.roots61
#check Binary73.F1E5.roots62
#check Binary73.F1E5.roots63
#check Binary73.F1E5.roots64
#check Binary73.F1E5.roots65
#check Binary73.F1E5.roots66
#check Binary73.F1E5.roots67
#check Binary73.F1E5.roots68
#check Binary73.F1E5.roots69
#check Binary73.F1E5.pass6

#print axioms Binary73.F1E5.roots60
#print axioms Binary73.F1E5.roots61
#print axioms Binary73.F1E5.roots62
#print axioms Binary73.F1E5.roots63
#print axioms Binary73.F1E5.roots64
#print axioms Binary73.F1E5.roots65
#print axioms Binary73.F1E5.roots66
#print axioms Binary73.F1E5.roots67
#print axioms Binary73.F1E5.roots68
#print axioms Binary73.F1E5.roots69
#print axioms Binary73.F1E5.pass6

end Binary73.F1E5

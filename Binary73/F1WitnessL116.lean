import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysB116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots110 : ∀ s : Fin 7, test q110 (Binary73.F2E2.boxFor q110) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots111 : ∀ s : Fin 7, test q111 (Binary73.F2E2.boxFor q111) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots112 : ∀ s : Fin 7, test q112 (Binary73.F2E2.boxFor q112) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots113 : ∀ s : Fin 7, test q113 (Binary73.F2E2.boxFor q113) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots114 : ∀ s : Fin 7, test q114 (Binary73.F2E2.boxFor q114) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots115 : ∀ s : Fin 7, test q115 (Binary73.F2E2.boxFor q115) s
    ((![(0,9),(0,9),(0,9),(0,9),(0,9),(0,9),(0,9)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots116 : ∀ s : Fin 7, test q116 (Binary73.F2E2.boxFor q116) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots117 : ∀ s : Fin 7, test q117 (Binary73.F2E2.boxFor q117) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots118 : ∀ s : Fin 7, test q118 (Binary73.F2E2.boxFor q118) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots119 : ∀ s : Fin 7, test q119 (Binary73.F2E2.boxFor q119) s
    ((![(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass11 (q : Binary73.F2E2.Key) (hq : q ∈ block11) : Pass q := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots110 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots111 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots112 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots113 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots114 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots115 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots116 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots117 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots118 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots119 s⟩))

#check Binary73.F1E5.roots110
#check Binary73.F1E5.roots111
#check Binary73.F1E5.roots112
#check Binary73.F1E5.roots113
#check Binary73.F1E5.roots114
#check Binary73.F1E5.roots115
#check Binary73.F1E5.roots116
#check Binary73.F1E5.roots117
#check Binary73.F1E5.roots118
#check Binary73.F1E5.roots119
#check Binary73.F1E5.pass11

#print axioms Binary73.F1E5.roots110
#print axioms Binary73.F1E5.roots111
#print axioms Binary73.F1E5.roots112
#print axioms Binary73.F1E5.roots113
#print axioms Binary73.F1E5.roots114
#print axioms Binary73.F1E5.roots115
#print axioms Binary73.F1E5.roots116
#print axioms Binary73.F1E5.roots117
#print axioms Binary73.F1E5.roots118
#print axioms Binary73.F1E5.roots119
#print axioms Binary73.F1E5.pass11

end Binary73.F1E5

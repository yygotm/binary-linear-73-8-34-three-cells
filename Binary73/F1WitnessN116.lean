import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysB116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots130 : ∀ s : Fin 7, test q130 (Binary73.F2E2.boxFor q130) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots131 : ∀ s : Fin 7, test q131 (Binary73.F2E2.boxFor q131) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots132 : ∀ s : Fin 7, test q132 (Binary73.F2E2.boxFor q132) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots133 : ∀ s : Fin 7, test q133 (Binary73.F2E2.boxFor q133) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots134 : ∀ s : Fin 7, test q134 (Binary73.F2E2.boxFor q134) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots135 : ∀ s : Fin 7, test q135 (Binary73.F2E2.boxFor q135) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots136 : ∀ s : Fin 7, test q136 (Binary73.F2E2.boxFor q136) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots137 : ∀ s : Fin 7, test q137 (Binary73.F2E2.boxFor q137) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots138 : ∀ s : Fin 7, test q138 (Binary73.F2E2.boxFor q138) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots139 : ∀ s : Fin 7, test q139 (Binary73.F2E2.boxFor q139) s
    ((![(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass13 (q : Binary73.F2E2.Key) (hq : q ∈ block13) : Pass q := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots130 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots131 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots132 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots133 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots134 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots135 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots136 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots137 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots138 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots139 s⟩))

#check Binary73.F1E5.roots130
#check Binary73.F1E5.roots131
#check Binary73.F1E5.roots132
#check Binary73.F1E5.roots133
#check Binary73.F1E5.roots134
#check Binary73.F1E5.roots135
#check Binary73.F1E5.roots136
#check Binary73.F1E5.roots137
#check Binary73.F1E5.roots138
#check Binary73.F1E5.roots139
#check Binary73.F1E5.pass13

#print axioms Binary73.F1E5.roots130
#print axioms Binary73.F1E5.roots131
#print axioms Binary73.F1E5.roots132
#print axioms Binary73.F1E5.roots133
#print axioms Binary73.F1E5.roots134
#print axioms Binary73.F1E5.roots135
#print axioms Binary73.F1E5.roots136
#print axioms Binary73.F1E5.roots137
#print axioms Binary73.F1E5.roots138
#print axioms Binary73.F1E5.roots139
#print axioms Binary73.F1E5.pass13

end Binary73.F1E5

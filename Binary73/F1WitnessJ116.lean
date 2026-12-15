import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysB116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots90 : ∀ s : Fin 7, test q90 (Binary73.F2E2.boxFor q90) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots91 : ∀ s : Fin 7, test q91 (Binary73.F2E2.boxFor q91) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots92 : ∀ s : Fin 7, test q92 (Binary73.F2E2.boxFor q92) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots93 : ∀ s : Fin 7, test q93 (Binary73.F2E2.boxFor q93) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots94 : ∀ s : Fin 7, test q94 (Binary73.F2E2.boxFor q94) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots95 : ∀ s : Fin 7, test q95 (Binary73.F2E2.boxFor q95) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots96 : ∀ s : Fin 7, test q96 (Binary73.F2E2.boxFor q96) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots97 : ∀ s : Fin 7, test q97 (Binary73.F2E2.boxFor q97) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots98 : ∀ s : Fin 7, test q98 (Binary73.F2E2.boxFor q98) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots99 : ∀ s : Fin 7, test q99 (Binary73.F2E2.boxFor q99) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass9 (q : Binary73.F2E2.Key) (hq : q ∈ block9) : Pass q := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots90 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots91 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots92 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots93 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots94 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots95 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots96 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots97 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots98 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots99 s⟩))

#check Binary73.F1E5.roots90
#check Binary73.F1E5.roots91
#check Binary73.F1E5.roots92
#check Binary73.F1E5.roots93
#check Binary73.F1E5.roots94
#check Binary73.F1E5.roots95
#check Binary73.F1E5.roots96
#check Binary73.F1E5.roots97
#check Binary73.F1E5.roots98
#check Binary73.F1E5.roots99
#check Binary73.F1E5.pass9

#print axioms Binary73.F1E5.roots90
#print axioms Binary73.F1E5.roots91
#print axioms Binary73.F1E5.roots92
#print axioms Binary73.F1E5.roots93
#print axioms Binary73.F1E5.roots94
#print axioms Binary73.F1E5.roots95
#print axioms Binary73.F1E5.roots96
#print axioms Binary73.F1E5.roots97
#print axioms Binary73.F1E5.roots98
#print axioms Binary73.F1E5.roots99
#print axioms Binary73.F1E5.pass9

end Binary73.F1E5

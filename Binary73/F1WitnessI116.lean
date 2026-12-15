import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysB116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices80 : Binary73.F2E6.choices q80 = [[3,1,2,2,3,1,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots80a : ∀ s : Fin 7, test q80 (Binary73.F2E6.pinned q80 [3,1,2,2,3,1,2]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots80b : ∀ s : Fin 7, test q80 (Binary73.F2E6.pinned q80 [2,2,2,1,3,1,3]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices81 : Binary73.F2E6.choices q81 = [[2,0,2,1,1,1,3],[3,1,2,0,1,1,2]] := by decide +kernel
theorem roots81a : ∀ s : Fin 7, test q81 (Binary73.F2E6.pinned q81 [2,0,2,1,1,1,3]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots81b : ∀ s : Fin 7, test q81 (Binary73.F2E6.pinned q81 [3,1,2,0,1,1,2]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices82 : Binary73.F2E6.choices q82 = [[3,1,2,2,3,1,2],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots82a : ∀ s : Fin 7, test q82 (Binary73.F2E6.pinned q82 [3,1,2,2,3,1,2]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots82b : ∀ s : Fin 7, test q82 (Binary73.F2E6.pinned q82 [2,0,2,1,3,1,1]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices83 : Binary73.F2E6.choices q83 = [[2,2,2,1,1,1,1],[3,1,2,0,1,1,2]] := by decide +kernel
theorem roots83a : ∀ s : Fin 7, test q83 (Binary73.F2E6.pinned q83 [2,2,2,1,1,1,1]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots83b : ∀ s : Fin 7, test q83 (Binary73.F2E6.pinned q83 [3,1,2,0,1,1,2]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots84 : ∀ s : Fin 7, test q84 (Binary73.F2E2.boxFor q84) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots85 : ∀ s : Fin 7, test q85 (Binary73.F2E2.boxFor q85) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots86 : ∀ s : Fin 7, test q86 (Binary73.F2E2.boxFor q86) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots87 : ∀ s : Fin 7, test q87 (Binary73.F2E2.boxFor q87) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots88 : ∀ s : Fin 7, test q88 (Binary73.F2E2.boxFor q88) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots89 : ∀ s : Fin 7, test q89 (Binary73.F2E2.boxFor q89) s
    ((![(0,13),(0,13),(0,10),(0,10),(0,13),(0,13),(0,10)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass8 (q : Binary73.F2E2.Key) (hq : q ∈ block8) : Pass q := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices80] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots80a s⟩
    · exact fun s => ⟨_,roots80b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices81] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots81a s⟩
    · exact fun s => ⟨_,roots81b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices82] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots82a s⟩
    · exact fun s => ⟨_,roots82b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices83] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots83a s⟩
    · exact fun s => ⟨_,roots83b s⟩
  · exact Or.inr (Or.inl (fun s => ⟨_,roots84 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots85 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots86 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots87 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots88 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots89 s⟩))

#check Binary73.F1E5.choices80
#check Binary73.F1E5.roots80a
#check Binary73.F1E5.roots80b
#check Binary73.F1E5.choices81
#check Binary73.F1E5.roots81a
#check Binary73.F1E5.roots81b
#check Binary73.F1E5.choices82
#check Binary73.F1E5.roots82a
#check Binary73.F1E5.roots82b
#check Binary73.F1E5.choices83
#check Binary73.F1E5.roots83a
#check Binary73.F1E5.roots83b
#check Binary73.F1E5.roots84
#check Binary73.F1E5.roots85
#check Binary73.F1E5.roots86
#check Binary73.F1E5.roots87
#check Binary73.F1E5.roots88
#check Binary73.F1E5.roots89
#check Binary73.F1E5.pass8

#print axioms Binary73.F1E5.choices80
#print axioms Binary73.F1E5.roots80a
#print axioms Binary73.F1E5.roots80b
#print axioms Binary73.F1E5.choices81
#print axioms Binary73.F1E5.roots81a
#print axioms Binary73.F1E5.roots81b
#print axioms Binary73.F1E5.choices82
#print axioms Binary73.F1E5.roots82a
#print axioms Binary73.F1E5.roots82b
#print axioms Binary73.F1E5.choices83
#print axioms Binary73.F1E5.roots83a
#print axioms Binary73.F1E5.roots83b
#print axioms Binary73.F1E5.roots84
#print axioms Binary73.F1E5.roots85
#print axioms Binary73.F1E5.roots86
#print axioms Binary73.F1E5.roots87
#print axioms Binary73.F1E5.roots88
#print axioms Binary73.F1E5.roots89
#print axioms Binary73.F1E5.pass8

end Binary73.F1E5

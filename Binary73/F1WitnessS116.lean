import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysC116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices180 : Binary73.F2E6.choices q180 = [[3,1,2,2,3,1,2],[2,1,1,2,2,1,1]] := by decide +kernel
theorem roots180a : ∀ s : Fin 7, test q180 (Binary73.F2E6.pinned q180 [3,1,2,2,3,1,2]) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots180b : ∀ s : Fin 7, test q180 (Binary73.F2E6.pinned q180 [2,1,1,2,2,1,1]) s
    ((![(0,7),(0,7),(0,7),(0,7),(0,7),(0,7),(0,7)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots181 : ∀ s : Fin 7, test q181 (Binary73.F2E2.boxFor q181) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty182 : Binary73.F2E2.boxFor q182 4 = [] := by decide +kernel
theorem roots183 : ∀ s : Fin 7, test q183 (Binary73.F2E2.boxFor q183) s
    ((![(0,13),(0,13),(0,13),(0,13),(0,13),(0,13),(0,13)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices184 : Binary73.F2E6.choices q184 = [[2,2,2,1,3,1,3],[3,1,2,1,2,2,3]] := by decide +kernel
theorem roots184a : ∀ s : Fin 7, test q184 (Binary73.F2E6.pinned q184 [2,2,2,1,3,1,3]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots184b : ∀ s : Fin 7, test q184 (Binary73.F2E6.pinned q184 [3,1,2,1,2,2,3]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty185 : Binary73.F2E2.boxFor q185 4 = [] := by decide +kernel
theorem choices186 : Binary73.F2E6.choices q186 = [[3,1,2,1,2,2,3],[2,0,2,1,1,1,3]] := by decide +kernel
theorem roots186a : ∀ s : Fin 7, test q186 (Binary73.F2E6.pinned q186 [3,1,2,1,2,2,3]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots186b : ∀ s : Fin 7, test q186 (Binary73.F2E6.pinned q186 [2,0,2,1,1,1,3]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty187 : Binary73.F2E2.boxFor q187 4 = [] := by decide +kernel
theorem choices188 : Binary73.F2E6.choices q188 = [[3,1,2,1,2,0,1],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots188a : ∀ s : Fin 7, test q188 (Binary73.F2E6.pinned q188 [3,1,2,1,2,0,1]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots188b : ∀ s : Fin 7, test q188 (Binary73.F2E6.pinned q188 [2,0,2,1,3,1,1]) s
    ((![(0,1),(0,1),(0,1),(0,1),(2,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty189 : Binary73.F2E2.boxFor q189 4 = [] := by decide +kernel

theorem pass18 (q : Binary73.F2E2.Key) (hq : q ∈ block18) : Pass q := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices180] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots180a s⟩
    · exact fun s => ⟨_,roots180b s⟩
  · exact Or.inr (Or.inl (fun s => ⟨_,roots181 s⟩))
  · exact Or.inl empty182
  · exact Or.inr (Or.inl (fun s => ⟨_,roots183 s⟩))
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices184] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots184a s⟩
    · exact fun s => ⟨_,roots184b s⟩
  · exact Or.inl empty185
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices186] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots186a s⟩
    · exact fun s => ⟨_,roots186b s⟩
  · exact Or.inl empty187
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices188] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots188a s⟩
    · exact fun s => ⟨_,roots188b s⟩
  · exact Or.inl empty189

#check Binary73.F1E5.choices180
#check Binary73.F1E5.roots180a
#check Binary73.F1E5.roots180b
#check Binary73.F1E5.roots181
#check Binary73.F1E5.empty182
#check Binary73.F1E5.roots183
#check Binary73.F1E5.choices184
#check Binary73.F1E5.roots184a
#check Binary73.F1E5.roots184b
#check Binary73.F1E5.empty185
#check Binary73.F1E5.choices186
#check Binary73.F1E5.roots186a
#check Binary73.F1E5.roots186b
#check Binary73.F1E5.empty187
#check Binary73.F1E5.choices188
#check Binary73.F1E5.roots188a
#check Binary73.F1E5.roots188b
#check Binary73.F1E5.empty189
#check Binary73.F1E5.pass18

#print axioms Binary73.F1E5.choices180
#print axioms Binary73.F1E5.roots180a
#print axioms Binary73.F1E5.roots180b
#print axioms Binary73.F1E5.roots181
#print axioms Binary73.F1E5.empty182
#print axioms Binary73.F1E5.roots183
#print axioms Binary73.F1E5.choices184
#print axioms Binary73.F1E5.roots184a
#print axioms Binary73.F1E5.roots184b
#print axioms Binary73.F1E5.empty185
#print axioms Binary73.F1E5.choices186
#print axioms Binary73.F1E5.roots186a
#print axioms Binary73.F1E5.roots186b
#print axioms Binary73.F1E5.empty187
#print axioms Binary73.F1E5.choices188
#print axioms Binary73.F1E5.roots188a
#print axioms Binary73.F1E5.roots188b
#print axioms Binary73.F1E5.empty189
#print axioms Binary73.F1E5.pass18

end Binary73.F1E5

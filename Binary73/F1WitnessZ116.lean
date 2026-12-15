import Binary73.F1Test116
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.F1KeysD116

namespace Binary73.F1E5
set_option maxHeartbeats 35000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem empty250 : Binary73.F2E2.boxFor q250 4 = [] := by decide +kernel
theorem empty251 : Binary73.F2E2.boxFor q251 4 = [] := by decide +kernel
theorem roots252 : ∀ s : Fin 7, test q252 (Binary73.F2E2.boxFor q252) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots253 : ∀ s : Fin 7, test q253 (Binary73.F2E2.boxFor q253) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots254 : ∀ s : Fin 7, test q254 (Binary73.F2E2.boxFor q254) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots255 : ∀ s : Fin 7, test q255 (Binary73.F2E2.boxFor q255) s
    ((![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem choices256 : Binary73.F2E6.choices q256 = [[3,2,3,1,2,1,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots256a : ∀ s : Fin 7, test q256 (Binary73.F2E6.pinned q256 [3,2,3,1,2,1,2]) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots256b : ∀ s : Fin 7, test q256 (Binary73.F2E6.pinned q256 [2,2,2,1,3,1,3]) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem empty257 : Binary73.F2E2.boxFor q257 4 = [] := by decide +kernel
theorem empty258 : Binary73.F2E2.boxFor q258 4 = [] := by decide +kernel
theorem choices259 : Binary73.F2E6.choices q259 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1]] := by decide +kernel
theorem roots259a : ∀ s : Fin 7, test q259 (Binary73.F2E6.pinned q259 [3,2,3,1,2,1,2]) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel
theorem roots259b : ∀ s : Fin 7, test q259 (Binary73.F2E6.pinned q259 [2,2,2,1,1,1,1]) s
    ((![(0,11),(0,11),(0,11),(0,11),(0,11),(0,11),(0,11)] : Fin 7 → Fin 3 × Fin 16) s) = true := by decide +kernel

theorem pass25 (q : Binary73.F2E2.Key) (hq : q ∈ block25) : Pass q := by
  simp only [block25,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty250
  · exact Or.inl empty251
  · exact Or.inr (Or.inl (fun s => ⟨_,roots252 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots253 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots254 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots255 s⟩))
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices256] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots256a s⟩
    · exact fun s => ⟨_,roots256b s⟩
  · exact Or.inl empty257
  · exact Or.inl empty258
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices259] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots259a s⟩
    · exact fun s => ⟨_,roots259b s⟩

#check Binary73.F1E5.empty250
#check Binary73.F1E5.empty251
#check Binary73.F1E5.roots252
#check Binary73.F1E5.roots253
#check Binary73.F1E5.roots254
#check Binary73.F1E5.roots255
#check Binary73.F1E5.choices256
#check Binary73.F1E5.roots256a
#check Binary73.F1E5.roots256b
#check Binary73.F1E5.empty257
#check Binary73.F1E5.empty258
#check Binary73.F1E5.choices259
#check Binary73.F1E5.roots259a
#check Binary73.F1E5.roots259b
#check Binary73.F1E5.pass25

#print axioms Binary73.F1E5.empty250
#print axioms Binary73.F1E5.empty251
#print axioms Binary73.F1E5.roots252
#print axioms Binary73.F1E5.roots253
#print axioms Binary73.F1E5.roots254
#print axioms Binary73.F1E5.roots255
#print axioms Binary73.F1E5.choices256
#print axioms Binary73.F1E5.roots256a
#print axioms Binary73.F1E5.roots256b
#print axioms Binary73.F1E5.empty257
#print axioms Binary73.F1E5.empty258
#print axioms Binary73.F1E5.choices259
#print axioms Binary73.F1E5.roots259a
#print axioms Binary73.F1E5.roots259b
#print axioms Binary73.F1E5.pass25

end Binary73.F1E5

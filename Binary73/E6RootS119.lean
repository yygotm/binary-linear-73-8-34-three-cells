import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysC119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices35 : Binary73.F2E6.choices q35 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots35a : ∀ s : Fin 7, Binary73.E6T2.test q35 (Binary73.F2E6.pinned q35 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots35b : ∀ s : Fin 7, Binary73.E6T2.test q35 (Binary73.F2E6.pinned q35 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices37 : Binary73.F2E6.choices q37 = [[2,1,1,1,1,2,2],[2,0,2,1,1,1,3]] := by decide +kernel
theorem roots37a : ∀ s : Fin 7, Binary73.E6T2.test q37 (Binary73.F2E6.pinned q37 [2,1,1,1,1,2,2]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots37b : ∀ s : Fin 7, Binary73.E6T2.test q37 (Binary73.F2E6.pinned q37 [2,0,2,1,1,1,3]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices40 : Binary73.F2E6.choices q40 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots40a : ∀ s : Fin 7, Binary73.E6T2.test q40 (Binary73.F2E6.pinned q40 [2,2,2,2,2,2,2]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots40b : ∀ s : Fin 7, Binary73.E6T2.test q40 (Binary73.F2E6.pinned q40 [2,1,3,2,2,1,3]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices42 : Binary73.F2E6.choices q42 = [[2,1,1,1,1,2,2],[2,0,2,1,1,1,3]] := by decide +kernel
theorem roots42a : ∀ s : Fin 7, Binary73.E6T2.test q42 (Binary73.F2E6.pinned q42 [2,1,1,1,1,2,2]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots42b : ∀ s : Fin 7, Binary73.E6T2.test q42 (Binary73.F2E6.pinned q42 [2,0,2,1,1,1,3]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices43 : Binary73.F2E6.choices q43 = [[2,2,2,2,2,2,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots43a : ∀ s : Fin 7, Binary73.E6T2.test q43 (Binary73.F2E6.pinned q43 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots43b : ∀ s : Fin 7, Binary73.E6T2.test q43 (Binary73.F2E6.pinned q43 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices45 : Binary73.F2E6.choices q45 = [[2,1,1,1,1,2,2],[2,1,1,0,2,1,3]] := by decide +kernel
theorem roots45a : ∀ s : Fin 7, Binary73.E6T2.test q45 (Binary73.F2E6.pinned q45 [2,1,1,1,1,2,2]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots45b : ∀ s : Fin 7, Binary73.E6T2.test q45 (Binary73.F2E6.pinned q45 [2,1,1,0,2,1,3]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass18 (q : Binary73.F2E2.Key) (hq : q ∈ block18) : Pass q := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices35] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots35a s⟩
    · exact fun s => ⟨_,roots35b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices37] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots37a s⟩
    · exact fun s => ⟨_,roots37b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices40] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots40a s⟩
    · exact fun s => ⟨_,roots40b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices42] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots42a s⟩
    · exact fun s => ⟨_,roots42b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices43] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots43a s⟩
    · exact fun s => ⟨_,roots43b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices45] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots45a s⟩
    · exact fun s => ⟨_,roots45b s⟩

#check Binary73.E6T2.choices35
#check Binary73.E6T2.roots35a
#check Binary73.E6T2.roots35b
#check Binary73.E6T2.choices37
#check Binary73.E6T2.roots37a
#check Binary73.E6T2.roots37b
#check Binary73.E6T2.choices40
#check Binary73.E6T2.roots40a
#check Binary73.E6T2.roots40b
#check Binary73.E6T2.choices42
#check Binary73.E6T2.roots42a
#check Binary73.E6T2.roots42b
#check Binary73.E6T2.choices43
#check Binary73.E6T2.roots43a
#check Binary73.E6T2.roots43b
#check Binary73.E6T2.choices45
#check Binary73.E6T2.roots45a
#check Binary73.E6T2.roots45b
#check Binary73.E6T2.pass18

#print axioms Binary73.E6T2.choices35
#print axioms Binary73.E6T2.roots35a
#print axioms Binary73.E6T2.roots35b
#print axioms Binary73.E6T2.choices37
#print axioms Binary73.E6T2.roots37a
#print axioms Binary73.E6T2.roots37b
#print axioms Binary73.E6T2.choices40
#print axioms Binary73.E6T2.roots40a
#print axioms Binary73.E6T2.roots40b
#print axioms Binary73.E6T2.choices42
#print axioms Binary73.E6T2.roots42a
#print axioms Binary73.E6T2.roots42b
#print axioms Binary73.E6T2.choices43
#print axioms Binary73.E6T2.roots43a
#print axioms Binary73.E6T2.roots43b
#print axioms Binary73.E6T2.choices45
#print axioms Binary73.E6T2.roots45a
#print axioms Binary73.E6T2.roots45b
#print axioms Binary73.E6T2.pass18

end Binary73.E6T2

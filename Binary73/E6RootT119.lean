import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysC119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices48 : Binary73.F2E6.choices q48 = [[2,2,2,2,2,2,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots48a : ∀ s : Fin 7, Binary73.E6T2.test q48 (Binary73.F2E6.pinned q48 [2,2,2,2,2,2,2]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots48b : ∀ s : Fin 7, Binary73.E6T2.test q48 (Binary73.F2E6.pinned q48 [2,2,2,1,3,1,3]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices50 : Binary73.F2E6.choices q50 = [[2,1,1,1,1,2,2],[2,1,1,0,2,1,3]] := by decide +kernel
theorem roots50a : ∀ s : Fin 7, Binary73.E6T2.test q50 (Binary73.F2E6.pinned q50 [2,1,1,1,1,2,2]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots50b : ∀ s : Fin 7, Binary73.E6T2.test q50 (Binary73.F2E6.pinned q50 [2,1,1,0,2,1,3]) s
    ((![(2,12,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices63 : Binary73.F2E6.choices q63 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots63a : ∀ s : Fin 7, Binary73.E6T2.test q63 (Binary73.F2E6.pinned q63 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots63b : ∀ s : Fin 7, Binary73.E6T2.test q63 (Binary73.F2E6.pinned q63 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices64 : Binary73.F2E6.choices q64 = [[2,1,1,1,1,2,2],[2,0,2,0,2,2,2]] := by decide +kernel
theorem roots64a : ∀ s : Fin 7, Binary73.E6T2.test q64 (Binary73.F2E6.pinned q64 [2,1,1,1,1,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots64b : ∀ s : Fin 7, Binary73.E6T2.test q64 (Binary73.F2E6.pinned q64 [2,0,2,0,2,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices67 : Binary73.F2E6.choices q67 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots67a : ∀ s : Fin 7, Binary73.E6T2.test q67 (Binary73.F2E6.pinned q67 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots67b : ∀ s : Fin 7, Binary73.E6T2.test q67 (Binary73.F2E6.pinned q67 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices68 : Binary73.F2E6.choices q68 = [[2,1,1,1,1,2,2],[2,0,2,0,2,2,2]] := by decide +kernel
theorem roots68a : ∀ s : Fin 7, Binary73.E6T2.test q68 (Binary73.F2E6.pinned q68 [2,1,1,1,1,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots68b : ∀ s : Fin 7, Binary73.E6T2.test q68 (Binary73.F2E6.pinned q68 [2,0,2,0,2,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass19 (q : Binary73.F2E2.Key) (hq : q ∈ block19) : Pass q := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices48] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots48a s⟩
    · exact fun s => ⟨_,roots48b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices50] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots50a s⟩
    · exact fun s => ⟨_,roots50b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices63] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots63a s⟩
    · exact fun s => ⟨_,roots63b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices64] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots64a s⟩
    · exact fun s => ⟨_,roots64b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices67] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots67a s⟩
    · exact fun s => ⟨_,roots67b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices68] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots68a s⟩
    · exact fun s => ⟨_,roots68b s⟩

#check Binary73.E6T2.choices48
#check Binary73.E6T2.roots48a
#check Binary73.E6T2.roots48b
#check Binary73.E6T2.choices50
#check Binary73.E6T2.roots50a
#check Binary73.E6T2.roots50b
#check Binary73.E6T2.choices63
#check Binary73.E6T2.roots63a
#check Binary73.E6T2.roots63b
#check Binary73.E6T2.choices64
#check Binary73.E6T2.roots64a
#check Binary73.E6T2.roots64b
#check Binary73.E6T2.choices67
#check Binary73.E6T2.roots67a
#check Binary73.E6T2.roots67b
#check Binary73.E6T2.choices68
#check Binary73.E6T2.roots68a
#check Binary73.E6T2.roots68b
#check Binary73.E6T2.pass19

#print axioms Binary73.E6T2.choices48
#print axioms Binary73.E6T2.roots48a
#print axioms Binary73.E6T2.roots48b
#print axioms Binary73.E6T2.choices50
#print axioms Binary73.E6T2.roots50a
#print axioms Binary73.E6T2.roots50b
#print axioms Binary73.E6T2.choices63
#print axioms Binary73.E6T2.roots63a
#print axioms Binary73.E6T2.roots63b
#print axioms Binary73.E6T2.choices64
#print axioms Binary73.E6T2.roots64a
#print axioms Binary73.E6T2.roots64b
#print axioms Binary73.E6T2.choices67
#print axioms Binary73.E6T2.roots67a
#print axioms Binary73.E6T2.roots67b
#print axioms Binary73.E6T2.choices68
#print axioms Binary73.E6T2.roots68a
#print axioms Binary73.E6T2.roots68b
#print axioms Binary73.E6T2.pass19

end Binary73.E6T2

import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysD119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices172 : Binary73.F2E6.choices q172 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots172a : ∀ s : Fin 7, Binary73.E6T2.test q172 (Binary73.F2E6.pinned q172 [2,2,2,2,2,2,2]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots172b : ∀ s : Fin 7, Binary73.E6T2.test q172 (Binary73.F2E6.pinned q172 [2,1,3,1,3,2,2]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices174 : Binary73.F2E6.choices q174 = [[2,1,1,2,2,1,1],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots174a : ∀ s : Fin 7, Binary73.E6T2.test q174 (Binary73.F2E6.pinned q174 [2,1,1,2,2,1,1]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots174b : ∀ s : Fin 7, Binary73.E6T2.test q174 (Binary73.F2E6.pinned q174 [2,0,2,1,3,1,1]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices195 : Binary73.F2E6.choices q195 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots195a : ∀ s : Fin 7, Binary73.E6T2.test q195 (Binary73.F2E6.pinned q195 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,5),(3,0,5),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots195b : ∀ s : Fin 7, Binary73.E6T2.test q195 (Binary73.F2E6.pinned q195 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,5),(3,0,5),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices197 : Binary73.F2E6.choices q197 = [[2,1,1,2,2,1,1],[2,0,2,2,2,0,2]] := by decide +kernel
theorem roots197a : ∀ s : Fin 7, Binary73.E6T2.test q197 (Binary73.F2E6.pinned q197 [2,1,1,2,2,1,1]) s
    ((![(2,1,9),(0,0,5),(3,0,5),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots197b : ∀ s : Fin 7, Binary73.E6T2.test q197 (Binary73.F2E6.pinned q197 [2,0,2,2,2,0,2]) s
    ((![(2,1,9),(0,0,5),(3,0,5),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices203 : Binary73.F2E6.choices q203 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots203a : ∀ s : Fin 7, Binary73.E6T2.test q203 (Binary73.F2E6.pinned q203 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(3,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots203b : ∀ s : Fin 7, Binary73.E6T2.test q203 (Binary73.F2E6.pinned q203 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,9),(3,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices205 : Binary73.F2E6.choices q205 = [[2,1,1,2,2,1,1],[2,0,2,2,2,0,2]] := by decide +kernel
theorem roots205a : ∀ s : Fin 7, Binary73.E6T2.test q205 (Binary73.F2E6.pinned q205 [2,1,1,2,2,1,1]) s
    ((![(2,1,9),(0,0,9),(3,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots205b : ∀ s : Fin 7, Binary73.E6T2.test q205 (Binary73.F2E6.pinned q205 [2,0,2,2,2,0,2]) s
    ((![(2,1,9),(0,0,9),(3,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass21 (q : Binary73.F2E2.Key) (hq : q ∈ block21) : Pass q := by
  simp only [block21,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices172] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots172a s⟩
    · exact fun s => ⟨_,roots172b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices174] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots174a s⟩
    · exact fun s => ⟨_,roots174b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices195] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots195a s⟩
    · exact fun s => ⟨_,roots195b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices197] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots197a s⟩
    · exact fun s => ⟨_,roots197b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices203] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots203a s⟩
    · exact fun s => ⟨_,roots203b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices205] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots205a s⟩
    · exact fun s => ⟨_,roots205b s⟩

#check Binary73.E6T2.choices172
#check Binary73.E6T2.roots172a
#check Binary73.E6T2.roots172b
#check Binary73.E6T2.choices174
#check Binary73.E6T2.roots174a
#check Binary73.E6T2.roots174b
#check Binary73.E6T2.choices195
#check Binary73.E6T2.roots195a
#check Binary73.E6T2.roots195b
#check Binary73.E6T2.choices197
#check Binary73.E6T2.roots197a
#check Binary73.E6T2.roots197b
#check Binary73.E6T2.choices203
#check Binary73.E6T2.roots203a
#check Binary73.E6T2.roots203b
#check Binary73.E6T2.choices205
#check Binary73.E6T2.roots205a
#check Binary73.E6T2.roots205b
#check Binary73.E6T2.pass21

#print axioms Binary73.E6T2.choices172
#print axioms Binary73.E6T2.roots172a
#print axioms Binary73.E6T2.roots172b
#print axioms Binary73.E6T2.choices174
#print axioms Binary73.E6T2.roots174a
#print axioms Binary73.E6T2.roots174b
#print axioms Binary73.E6T2.choices195
#print axioms Binary73.E6T2.roots195a
#print axioms Binary73.E6T2.roots195b
#print axioms Binary73.E6T2.choices197
#print axioms Binary73.E6T2.roots197a
#print axioms Binary73.E6T2.roots197b
#print axioms Binary73.E6T2.choices203
#print axioms Binary73.E6T2.roots203a
#print axioms Binary73.E6T2.roots203b
#print axioms Binary73.E6T2.choices205
#print axioms Binary73.E6T2.roots205a
#print axioms Binary73.E6T2.roots205b
#print axioms Binary73.E6T2.pass21

end Binary73.E6T2

import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysC119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices159 : Binary73.F2E6.choices q159 = [[2,2,2,2,2,2,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots159a : ∀ s : Fin 7, Binary73.E6T2.test q159 (Binary73.F2E6.pinned q159 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots159b : ∀ s : Fin 7, Binary73.E6T2.test q159 (Binary73.F2E6.pinned q159 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices161 : Binary73.F2E6.choices q161 = [[2,1,1,2,2,1,1],[2,1,1,1,3,0,2]] := by decide +kernel
theorem roots161a : ∀ s : Fin 7, Binary73.E6T2.test q161 (Binary73.F2E6.pinned q161 [2,1,1,2,2,1,1]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots161b : ∀ s : Fin 7, Binary73.E6T2.test q161 (Binary73.F2E6.pinned q161 [2,1,1,1,3,0,2]) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices164 : Binary73.F2E6.choices q164 = [[2,2,2,2,2,2,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots164a : ∀ s : Fin 7, Binary73.E6T2.test q164 (Binary73.F2E6.pinned q164 [2,2,2,2,2,2,2]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots164b : ∀ s : Fin 7, Binary73.E6T2.test q164 (Binary73.F2E6.pinned q164 [2,2,2,1,3,1,3]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices166 : Binary73.F2E6.choices q166 = [[2,1,1,2,2,1,1],[2,1,1,1,3,0,2]] := by decide +kernel
theorem roots166a : ∀ s : Fin 7, Binary73.E6T2.test q166 (Binary73.F2E6.pinned q166 [2,1,1,2,2,1,1]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots166b : ∀ s : Fin 7, Binary73.E6T2.test q166 (Binary73.F2E6.pinned q166 [2,1,1,1,3,0,2]) s
    ((![(2,4,1),(2,1,1),(2,1,9),(2,1,9),(2,1,1),(2,1,9),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices167 : Binary73.F2E6.choices q167 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots167a : ∀ s : Fin 7, Binary73.E6T2.test q167 (Binary73.F2E6.pinned q167 [2,2,2,2,2,2,2]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots167b : ∀ s : Fin 7, Binary73.E6T2.test q167 (Binary73.F2E6.pinned q167 [2,1,3,1,3,2,2]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices169 : Binary73.F2E6.choices q169 = [[2,1,1,2,2,1,1],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots169a : ∀ s : Fin 7, Binary73.E6T2.test q169 (Binary73.F2E6.pinned q169 [2,1,1,2,2,1,1]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots169b : ∀ s : Fin 7, Binary73.E6T2.test q169 (Binary73.F2E6.pinned q169 [2,0,2,1,3,1,1]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass20 (q : Binary73.F2E2.Key) (hq : q ∈ block20) : Pass q := by
  simp only [block20,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices159] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots159a s⟩
    · exact fun s => ⟨_,roots159b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices161] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots161a s⟩
    · exact fun s => ⟨_,roots161b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices164] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots164a s⟩
    · exact fun s => ⟨_,roots164b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices166] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots166a s⟩
    · exact fun s => ⟨_,roots166b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices167] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots167a s⟩
    · exact fun s => ⟨_,roots167b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices169] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots169a s⟩
    · exact fun s => ⟨_,roots169b s⟩

#check Binary73.E6T2.choices159
#check Binary73.E6T2.roots159a
#check Binary73.E6T2.roots159b
#check Binary73.E6T2.choices161
#check Binary73.E6T2.roots161a
#check Binary73.E6T2.roots161b
#check Binary73.E6T2.choices164
#check Binary73.E6T2.roots164a
#check Binary73.E6T2.roots164b
#check Binary73.E6T2.choices166
#check Binary73.E6T2.roots166a
#check Binary73.E6T2.roots166b
#check Binary73.E6T2.choices167
#check Binary73.E6T2.roots167a
#check Binary73.E6T2.roots167b
#check Binary73.E6T2.choices169
#check Binary73.E6T2.roots169a
#check Binary73.E6T2.roots169b
#check Binary73.E6T2.pass20

#print axioms Binary73.E6T2.choices159
#print axioms Binary73.E6T2.roots159a
#print axioms Binary73.E6T2.roots159b
#print axioms Binary73.E6T2.choices161
#print axioms Binary73.E6T2.roots161a
#print axioms Binary73.E6T2.roots161b
#print axioms Binary73.E6T2.choices164
#print axioms Binary73.E6T2.roots164a
#print axioms Binary73.E6T2.roots164b
#print axioms Binary73.E6T2.choices166
#print axioms Binary73.E6T2.roots166a
#print axioms Binary73.E6T2.roots166b
#print axioms Binary73.E6T2.choices167
#print axioms Binary73.E6T2.roots167a
#print axioms Binary73.E6T2.roots167b
#print axioms Binary73.E6T2.choices169
#print axioms Binary73.E6T2.roots169a
#print axioms Binary73.E6T2.roots169b
#print axioms Binary73.E6T2.pass20

end Binary73.E6T2

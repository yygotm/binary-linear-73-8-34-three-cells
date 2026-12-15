import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysD119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices239 : Binary73.F2E6.choices q239 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots239a : ∀ s : Fin 7, Binary73.E6T2.test q239 (Binary73.F2E6.pinned q239 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots239b : ∀ s : Fin 7, Binary73.E6T2.test q239 (Binary73.F2E6.pinned q239 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices241 : Binary73.F2E6.choices q241 = [[2,2,2,1,1,1,1],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots241a : ∀ s : Fin 7, Binary73.E6T2.test q241 (Binary73.F2E6.pinned q241 [2,2,2,1,1,1,1]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots241b : ∀ s : Fin 7, Binary73.E6T2.test q241 (Binary73.F2E6.pinned q241 [2,1,3,1,1,0,2]) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices244 : Binary73.F2E6.choices q244 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots244a : ∀ s : Fin 7, Binary73.E6T2.test q244 (Binary73.F2E6.pinned q244 [2,2,2,2,2,2,2]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots244b : ∀ s : Fin 7, Binary73.E6T2.test q244 (Binary73.F2E6.pinned q244 [2,1,3,2,2,1,3]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices246 : Binary73.F2E6.choices q246 = [[2,2,2,1,1,1,1],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots246a : ∀ s : Fin 7, Binary73.E6T2.test q246 (Binary73.F2E6.pinned q246 [2,2,2,1,1,1,1]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots246b : ∀ s : Fin 7, Binary73.E6T2.test q246 (Binary73.F2E6.pinned q246 [2,1,3,1,1,0,2]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices247 : Binary73.F2E6.choices q247 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots247a : ∀ s : Fin 7, Binary73.E6T2.test q247 (Binary73.F2E6.pinned q247 [2,2,2,2,2,2,2]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots247b : ∀ s : Fin 7, Binary73.E6T2.test q247 (Binary73.F2E6.pinned q247 [2,1,3,1,3,2,2]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices249 : Binary73.F2E6.choices q249 = [[2,2,2,1,1,1,1],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots249a : ∀ s : Fin 7, Binary73.E6T2.test q249 (Binary73.F2E6.pinned q249 [2,2,2,1,1,1,1]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots249b : ∀ s : Fin 7, Binary73.E6T2.test q249 (Binary73.F2E6.pinned q249 [2,1,3,0,2,1,1]) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass22 (q : Binary73.F2E2.Key) (hq : q ∈ block22) : Pass q := by
  simp only [block22,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices239] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots239a s⟩
    · exact fun s => ⟨_,roots239b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices241] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots241a s⟩
    · exact fun s => ⟨_,roots241b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices244] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots244a s⟩
    · exact fun s => ⟨_,roots244b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices246] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots246a s⟩
    · exact fun s => ⟨_,roots246b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices247] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots247a s⟩
    · exact fun s => ⟨_,roots247b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices249] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots249a s⟩
    · exact fun s => ⟨_,roots249b s⟩

#check Binary73.E6T2.choices239
#check Binary73.E6T2.roots239a
#check Binary73.E6T2.roots239b
#check Binary73.E6T2.choices241
#check Binary73.E6T2.roots241a
#check Binary73.E6T2.roots241b
#check Binary73.E6T2.choices244
#check Binary73.E6T2.roots244a
#check Binary73.E6T2.roots244b
#check Binary73.E6T2.choices246
#check Binary73.E6T2.roots246a
#check Binary73.E6T2.roots246b
#check Binary73.E6T2.choices247
#check Binary73.E6T2.roots247a
#check Binary73.E6T2.roots247b
#check Binary73.E6T2.choices249
#check Binary73.E6T2.roots249a
#check Binary73.E6T2.roots249b
#check Binary73.E6T2.pass22

#print axioms Binary73.E6T2.choices239
#print axioms Binary73.E6T2.roots239a
#print axioms Binary73.E6T2.roots239b
#print axioms Binary73.E6T2.choices241
#print axioms Binary73.E6T2.roots241a
#print axioms Binary73.E6T2.roots241b
#print axioms Binary73.E6T2.choices244
#print axioms Binary73.E6T2.roots244a
#print axioms Binary73.E6T2.roots244b
#print axioms Binary73.E6T2.choices246
#print axioms Binary73.E6T2.roots246a
#print axioms Binary73.E6T2.roots246b
#print axioms Binary73.E6T2.choices247
#print axioms Binary73.E6T2.roots247a
#print axioms Binary73.E6T2.roots247b
#print axioms Binary73.E6T2.choices249
#print axioms Binary73.E6T2.roots249a
#print axioms Binary73.E6T2.roots249b
#print axioms Binary73.E6T2.pass22

end Binary73.E6T2

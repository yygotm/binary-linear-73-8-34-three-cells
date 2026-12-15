import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysD119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices305 : Binary73.F2E6.choices q305 = [[2,2,2,2,2,2,2],[3,1,2,1,2,2,3]] := by decide +kernel
theorem roots305a : ∀ s : Fin 7, Binary73.E6T2.test q305 (Binary73.F2E6.pinned q305 [2,2,2,2,2,2,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots305b : ∀ s : Fin 7, Binary73.E6T2.test q305 (Binary73.F2E6.pinned q305 [3,1,2,1,2,2,3]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices309 : Binary73.F2E6.choices q309 = [[2,2,2,1,1,1,1],[3,1,2,0,1,1,2]] := by decide +kernel
theorem roots309a : ∀ s : Fin 7, Binary73.E6T2.test q309 (Binary73.F2E6.pinned q309 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots309b : ∀ s : Fin 7, Binary73.E6T2.test q309 (Binary73.F2E6.pinned q309 [3,1,2,0,1,1,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices311 : Binary73.F2E6.choices q311 = [[2,2,2,2,2,2,2],[3,1,2,2,3,1,2]] := by decide +kernel
theorem roots311a : ∀ s : Fin 7, Binary73.E6T2.test q311 (Binary73.F2E6.pinned q311 [2,2,2,2,2,2,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots311b : ∀ s : Fin 7, Binary73.E6T2.test q311 (Binary73.F2E6.pinned q311 [3,1,2,2,3,1,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices312 : Binary73.F2E6.choices q312 = [[3,2,3,1,2,1,2],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots312a : ∀ s : Fin 7, Binary73.E6T2.test q312 (Binary73.F2E6.pinned q312 [3,2,3,1,2,1,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots312b : ∀ s : Fin 7, Binary73.E6T2.test q312 (Binary73.F2E6.pinned q312 [2,1,3,1,1,0,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices313 : Binary73.F2E6.choices q313 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots313a : ∀ s : Fin 7, Binary73.E6T2.test q313 (Binary73.F2E6.pinned q313 [2,2,2,2,2,2,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots313b : ∀ s : Fin 7, Binary73.E6T2.test q313 (Binary73.F2E6.pinned q313 [2,1,3,2,2,1,3]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices314 : Binary73.F2E6.choices q314 = [[3,2,3,1,2,1,2],[3,1,2,1,2,0,1]] := by decide +kernel
theorem roots314a : ∀ s : Fin 7, Binary73.E6T2.test q314 (Binary73.F2E6.pinned q314 [3,2,3,1,2,1,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots314b : ∀ s : Fin 7, Binary73.E6T2.test q314 (Binary73.F2E6.pinned q314 [3,1,2,1,2,0,1]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass25 (q : Binary73.F2E2.Key) (hq : q ∈ block25) : Pass q := by
  simp only [block25,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices305] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots305a s⟩
    · exact fun s => ⟨_,roots305b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices309] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots309a s⟩
    · exact fun s => ⟨_,roots309b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices311] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots311a s⟩
    · exact fun s => ⟨_,roots311b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices312] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots312a s⟩
    · exact fun s => ⟨_,roots312b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices313] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots313a s⟩
    · exact fun s => ⟨_,roots313b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices314] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots314a s⟩
    · exact fun s => ⟨_,roots314b s⟩

#check Binary73.E6T2.choices305
#check Binary73.E6T2.roots305a
#check Binary73.E6T2.roots305b
#check Binary73.E6T2.choices309
#check Binary73.E6T2.roots309a
#check Binary73.E6T2.roots309b
#check Binary73.E6T2.choices311
#check Binary73.E6T2.roots311a
#check Binary73.E6T2.roots311b
#check Binary73.E6T2.choices312
#check Binary73.E6T2.roots312a
#check Binary73.E6T2.roots312b
#check Binary73.E6T2.choices313
#check Binary73.E6T2.roots313a
#check Binary73.E6T2.roots313b
#check Binary73.E6T2.choices314
#check Binary73.E6T2.roots314a
#check Binary73.E6T2.roots314b
#check Binary73.E6T2.pass25

#print axioms Binary73.E6T2.choices305
#print axioms Binary73.E6T2.roots305a
#print axioms Binary73.E6T2.roots305b
#print axioms Binary73.E6T2.choices309
#print axioms Binary73.E6T2.roots309a
#print axioms Binary73.E6T2.roots309b
#print axioms Binary73.E6T2.choices311
#print axioms Binary73.E6T2.roots311a
#print axioms Binary73.E6T2.roots311b
#print axioms Binary73.E6T2.choices312
#print axioms Binary73.E6T2.roots312a
#print axioms Binary73.E6T2.roots312b
#print axioms Binary73.E6T2.choices313
#print axioms Binary73.E6T2.roots313a
#print axioms Binary73.E6T2.roots313b
#print axioms Binary73.E6T2.choices314
#print axioms Binary73.E6T2.roots314a
#print axioms Binary73.E6T2.roots314b
#print axioms Binary73.E6T2.pass25

end Binary73.E6T2

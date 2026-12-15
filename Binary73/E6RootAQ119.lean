import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysG119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices348 : Binary73.F2E6.choices q348 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,1,2,0,1],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots348a : ∀ s : Fin 7, Binary73.E6T2.test q348 (Binary73.F2E6.pinned q348 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots348b : ∀ s : Fin 7, Binary73.E6T2.test q348 (Binary73.F2E6.pinned q348 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots348c : ∀ s : Fin 7, Binary73.E6T2.test q348 (Binary73.F2E6.pinned q348 [3,1,2,1,2,0,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots348d : ∀ s : Fin 7, Binary73.E6T2.test q348 (Binary73.F2E6.pinned q348 [2,1,3,1,1,0,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices349 : Binary73.F2E6.choices q349 = [[3,2,3,1,2,1,2],[2,2,2,1,3,1,3],[3,1,2,1,2,2,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots349a : ∀ s : Fin 7, Binary73.E6T2.test q349 (Binary73.F2E6.pinned q349 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots349b : ∀ s : Fin 7, Binary73.E6T2.test q349 (Binary73.F2E6.pinned q349 [2,2,2,1,3,1,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots349c : ∀ s : Fin 7, Binary73.E6T2.test q349 (Binary73.F2E6.pinned q349 [3,1,2,1,2,2,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots349d : ∀ s : Fin 7, Binary73.E6T2.test q349 (Binary73.F2E6.pinned q349 [2,1,3,1,3,2,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices350 : Binary73.F2E6.choices q350 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,1,2,0,1],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots350a : ∀ s : Fin 7, Binary73.E6T2.test q350 (Binary73.F2E6.pinned q350 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots350b : ∀ s : Fin 7, Binary73.E6T2.test q350 (Binary73.F2E6.pinned q350 [2,2,2,1,1,1,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots350c : ∀ s : Fin 7, Binary73.E6T2.test q350 (Binary73.F2E6.pinned q350 [3,1,2,1,2,0,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots350d : ∀ s : Fin 7, Binary73.E6T2.test q350 (Binary73.F2E6.pinned q350 [2,1,3,1,1,0,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,14,11),(3,14,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass42 (q : Binary73.F2E2.Key) (hq : q ∈ block42) : Pass q := by
  simp only [block42,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices348] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots348a s⟩
    · exact fun s => ⟨_,roots348b s⟩
    · exact fun s => ⟨_,roots348c s⟩
    · exact fun s => ⟨_,roots348d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices349] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots349a s⟩
    · exact fun s => ⟨_,roots349b s⟩
    · exact fun s => ⟨_,roots349c s⟩
    · exact fun s => ⟨_,roots349d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices350] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots350a s⟩
    · exact fun s => ⟨_,roots350b s⟩
    · exact fun s => ⟨_,roots350c s⟩
    · exact fun s => ⟨_,roots350d s⟩

#check Binary73.E6T2.choices348
#check Binary73.E6T2.roots348a
#check Binary73.E6T2.roots348b
#check Binary73.E6T2.roots348c
#check Binary73.E6T2.roots348d
#check Binary73.E6T2.choices349
#check Binary73.E6T2.roots349a
#check Binary73.E6T2.roots349b
#check Binary73.E6T2.roots349c
#check Binary73.E6T2.roots349d
#check Binary73.E6T2.choices350
#check Binary73.E6T2.roots350a
#check Binary73.E6T2.roots350b
#check Binary73.E6T2.roots350c
#check Binary73.E6T2.roots350d
#check Binary73.E6T2.pass42

#print axioms Binary73.E6T2.choices348
#print axioms Binary73.E6T2.roots348a
#print axioms Binary73.E6T2.roots348b
#print axioms Binary73.E6T2.roots348c
#print axioms Binary73.E6T2.roots348d
#print axioms Binary73.E6T2.choices349
#print axioms Binary73.E6T2.roots349a
#print axioms Binary73.E6T2.roots349b
#print axioms Binary73.E6T2.roots349c
#print axioms Binary73.E6T2.roots349d
#print axioms Binary73.E6T2.choices350
#print axioms Binary73.E6T2.roots350a
#print axioms Binary73.E6T2.roots350b
#print axioms Binary73.E6T2.roots350c
#print axioms Binary73.E6T2.roots350d
#print axioms Binary73.E6T2.pass42

end Binary73.E6T2

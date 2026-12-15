import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysD119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices275 : Binary73.F2E6.choices q275 = [[2,2,2,2,2,2,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots275a : ∀ s : Fin 7, Binary73.E6T2.test q275 (Binary73.F2E6.pinned q275 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots275b : ∀ s : Fin 7, Binary73.E6T2.test q275 (Binary73.F2E6.pinned q275 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices278 : Binary73.F2E6.choices q278 = [[2,2,2,1,1,1,1],[2,2,2,0,2,0,2]] := by decide +kernel
theorem roots278a : ∀ s : Fin 7, Binary73.E6T2.test q278 (Binary73.F2E6.pinned q278 [2,2,2,1,1,1,1]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots278b : ∀ s : Fin 7, Binary73.E6T2.test q278 (Binary73.F2E6.pinned q278 [2,2,2,0,2,0,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices287 : Binary73.F2E6.choices q287 = [[2,2,2,2,2,2,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots287a : ∀ s : Fin 7, Binary73.E6T2.test q287 (Binary73.F2E6.pinned q287 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots287b : ∀ s : Fin 7, Binary73.E6T2.test q287 (Binary73.F2E6.pinned q287 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices290 : Binary73.F2E6.choices q290 = [[2,2,2,1,1,1,1],[2,2,2,0,2,0,2]] := by decide +kernel
theorem roots290a : ∀ s : Fin 7, Binary73.E6T2.test q290 (Binary73.F2E6.pinned q290 [2,2,2,1,1,1,1]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots290b : ∀ s : Fin 7, Binary73.E6T2.test q290 (Binary73.F2E6.pinned q290 [2,2,2,0,2,0,2]) s
    ((![(2,1,5),(0,0,5),(3,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices295 : Binary73.F2E6.choices q295 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots295a : ∀ s : Fin 7, Binary73.E6T2.test q295 (Binary73.F2E6.pinned q295 [2,2,2,2,2,2,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots295b : ∀ s : Fin 7, Binary73.E6T2.test q295 (Binary73.F2E6.pinned q295 [2,1,3,1,3,2,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices296 : Binary73.F2E6.choices q296 = [[2,2,2,1,1,1,1],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots296a : ∀ s : Fin 7, Binary73.E6T2.test q296 (Binary73.F2E6.pinned q296 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots296b : ∀ s : Fin 7, Binary73.E6T2.test q296 (Binary73.F2E6.pinned q296 [2,1,3,0,2,1,1]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass24 (q : Binary73.F2E2.Key) (hq : q ∈ block24) : Pass q := by
  simp only [block24,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices275] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots275a s⟩
    · exact fun s => ⟨_,roots275b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices278] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots278a s⟩
    · exact fun s => ⟨_,roots278b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices287] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots287a s⟩
    · exact fun s => ⟨_,roots287b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices290] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots290a s⟩
    · exact fun s => ⟨_,roots290b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices295] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots295a s⟩
    · exact fun s => ⟨_,roots295b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices296] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots296a s⟩
    · exact fun s => ⟨_,roots296b s⟩

#check Binary73.E6T2.choices275
#check Binary73.E6T2.roots275a
#check Binary73.E6T2.roots275b
#check Binary73.E6T2.choices278
#check Binary73.E6T2.roots278a
#check Binary73.E6T2.roots278b
#check Binary73.E6T2.choices287
#check Binary73.E6T2.roots287a
#check Binary73.E6T2.roots287b
#check Binary73.E6T2.choices290
#check Binary73.E6T2.roots290a
#check Binary73.E6T2.roots290b
#check Binary73.E6T2.choices295
#check Binary73.E6T2.roots295a
#check Binary73.E6T2.roots295b
#check Binary73.E6T2.choices296
#check Binary73.E6T2.roots296a
#check Binary73.E6T2.roots296b
#check Binary73.E6T2.pass24

#print axioms Binary73.E6T2.choices275
#print axioms Binary73.E6T2.roots275a
#print axioms Binary73.E6T2.roots275b
#print axioms Binary73.E6T2.choices278
#print axioms Binary73.E6T2.roots278a
#print axioms Binary73.E6T2.roots278b
#print axioms Binary73.E6T2.choices287
#print axioms Binary73.E6T2.roots287a
#print axioms Binary73.E6T2.roots287b
#print axioms Binary73.E6T2.choices290
#print axioms Binary73.E6T2.roots290a
#print axioms Binary73.E6T2.roots290b
#print axioms Binary73.E6T2.choices295
#print axioms Binary73.E6T2.roots295a
#print axioms Binary73.E6T2.roots295b
#print axioms Binary73.E6T2.choices296
#print axioms Binary73.E6T2.roots296a
#print axioms Binary73.E6T2.roots296b
#print axioms Binary73.E6T2.pass24

end Binary73.E6T2

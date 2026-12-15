import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysF119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices271 : Binary73.F2E6.choices q271 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots271a : ∀ s : Fin 7, Binary73.E6T2.test q271 (Binary73.F2E6.pinned q271 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots271b : ∀ s : Fin 7, Binary73.E6T2.test q271 (Binary73.F2E6.pinned q271 [2,1,3,2,2,1,3]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots271c : ∀ s : Fin 7, Binary73.E6T2.test q271 (Binary73.F2E6.pinned q271 [2,2,2,1,3,1,3]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots271d : ∀ s : Fin 7, Binary73.E6T2.test q271 (Binary73.F2E6.pinned q271 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices272 : Binary73.F2E6.choices q272 = [[2,2,2,1,1,1,1],[2,1,3,1,1,0,2],[2,2,2,0,2,0,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots272a : ∀ s : Fin 7, Binary73.E6T2.test q272 (Binary73.F2E6.pinned q272 [2,2,2,1,1,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots272b : ∀ s : Fin 7, Binary73.E6T2.test q272 (Binary73.F2E6.pinned q272 [2,1,3,1,1,0,2]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots272c : ∀ s : Fin 7, Binary73.E6T2.test q272 (Binary73.F2E6.pinned q272 [2,2,2,0,2,0,2]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots272d : ∀ s : Fin 7, Binary73.E6T2.test q272 (Binary73.F2E6.pinned q272 [2,1,3,0,2,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices273 : Binary73.F2E6.choices q273 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots273a : ∀ s : Fin 7, Binary73.E6T2.test q273 (Binary73.F2E6.pinned q273 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots273b : ∀ s : Fin 7, Binary73.E6T2.test q273 (Binary73.F2E6.pinned q273 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots273c : ∀ s : Fin 7, Binary73.E6T2.test q273 (Binary73.F2E6.pinned q273 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots273d : ∀ s : Fin 7, Binary73.E6T2.test q273 (Binary73.F2E6.pinned q273 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass35 (q : Binary73.F2E2.Key) (hq : q ∈ block35) : Pass q := by
  simp only [block35,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices271] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots271a s⟩
    · exact fun s => ⟨_,roots271b s⟩
    · exact fun s => ⟨_,roots271c s⟩
    · exact fun s => ⟨_,roots271d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices272] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots272a s⟩
    · exact fun s => ⟨_,roots272b s⟩
    · exact fun s => ⟨_,roots272c s⟩
    · exact fun s => ⟨_,roots272d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices273] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots273a s⟩
    · exact fun s => ⟨_,roots273b s⟩
    · exact fun s => ⟨_,roots273c s⟩
    · exact fun s => ⟨_,roots273d s⟩

#check Binary73.E6T2.choices271
#check Binary73.E6T2.roots271a
#check Binary73.E6T2.roots271b
#check Binary73.E6T2.roots271c
#check Binary73.E6T2.roots271d
#check Binary73.E6T2.choices272
#check Binary73.E6T2.roots272a
#check Binary73.E6T2.roots272b
#check Binary73.E6T2.roots272c
#check Binary73.E6T2.roots272d
#check Binary73.E6T2.choices273
#check Binary73.E6T2.roots273a
#check Binary73.E6T2.roots273b
#check Binary73.E6T2.roots273c
#check Binary73.E6T2.roots273d
#check Binary73.E6T2.pass35

#print axioms Binary73.E6T2.choices271
#print axioms Binary73.E6T2.roots271a
#print axioms Binary73.E6T2.roots271b
#print axioms Binary73.E6T2.roots271c
#print axioms Binary73.E6T2.roots271d
#print axioms Binary73.E6T2.choices272
#print axioms Binary73.E6T2.roots272a
#print axioms Binary73.E6T2.roots272b
#print axioms Binary73.E6T2.roots272c
#print axioms Binary73.E6T2.roots272d
#print axioms Binary73.E6T2.choices273
#print axioms Binary73.E6T2.roots273a
#print axioms Binary73.E6T2.roots273b
#print axioms Binary73.E6T2.roots273c
#print axioms Binary73.E6T2.roots273d
#print axioms Binary73.E6T2.pass35

end Binary73.E6T2

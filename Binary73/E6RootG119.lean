import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysA119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots32 : ∀ s : Fin 7, Binary73.E6T2.test q32 (Binary73.F2E2.boxFor q32) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots33 : ∀ s : Fin 7, Binary73.E6T2.test q33 (Binary73.F2E2.boxFor q33) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots34 : ∀ s : Fin 7, Binary73.E6T2.test q34 (Binary73.F2E2.boxFor q34) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots36 : ∀ s : Fin 7, Binary73.E6T2.test q36 (Binary73.F2E2.boxFor q36) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots38 : ∀ s : Fin 7, Binary73.E6T2.test q38 (Binary73.F2E2.boxFor q38) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots39 : ∀ s : Fin 7, Binary73.E6T2.test q39 (Binary73.F2E2.boxFor q39) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots41 : ∀ s : Fin 7, Binary73.E6T2.test q41 (Binary73.F2E2.boxFor q41) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots44 : ∀ s : Fin 7, Binary73.E6T2.test q44 (Binary73.F2E2.boxFor q44) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots46 : ∀ s : Fin 7, Binary73.E6T2.test q46 (Binary73.F2E2.boxFor q46) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots47 : ∀ s : Fin 7, Binary73.E6T2.test q47 (Binary73.F2E2.boxFor q47) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots49 : ∀ s : Fin 7, Binary73.E6T2.test q49 (Binary73.F2E2.boxFor q49) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots51 : ∀ s : Fin 7, Binary73.E6T2.test q51 (Binary73.F2E2.boxFor q51) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass6 (q : Binary73.F2E2.Key) (hq : q ∈ block6) : Pass q := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots32 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots33 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots34 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots36 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots38 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots39 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots41 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots44 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots46 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots47 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots49 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots51 s⟩))

#check Binary73.E6T2.roots32
#check Binary73.E6T2.roots33
#check Binary73.E6T2.roots34
#check Binary73.E6T2.roots36
#check Binary73.E6T2.roots38
#check Binary73.E6T2.roots39
#check Binary73.E6T2.roots41
#check Binary73.E6T2.roots44
#check Binary73.E6T2.roots46
#check Binary73.E6T2.roots47
#check Binary73.E6T2.roots49
#check Binary73.E6T2.roots51
#check Binary73.E6T2.pass6

#print axioms Binary73.E6T2.roots32
#print axioms Binary73.E6T2.roots33
#print axioms Binary73.E6T2.roots34
#print axioms Binary73.E6T2.roots36
#print axioms Binary73.E6T2.roots38
#print axioms Binary73.E6T2.roots39
#print axioms Binary73.E6T2.roots41
#print axioms Binary73.E6T2.roots44
#print axioms Binary73.E6T2.roots46
#print axioms Binary73.E6T2.roots47
#print axioms Binary73.E6T2.roots49
#print axioms Binary73.E6T2.roots51
#print axioms Binary73.E6T2.pass6

end Binary73.E6T2

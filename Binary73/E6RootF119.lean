import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysA119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots20 : ∀ s : Fin 7, Binary73.E6T2.test q20 (Binary73.F2E2.boxFor q20) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots21 : ∀ s : Fin 7, Binary73.E6T2.test q21 (Binary73.F2E2.boxFor q21) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots22 : ∀ s : Fin 7, Binary73.E6T2.test q22 (Binary73.F2E2.boxFor q22) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots23 : ∀ s : Fin 7, Binary73.E6T2.test q23 (Binary73.F2E2.boxFor q23) s
    ((![(2,1,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots24 : ∀ s : Fin 7, Binary73.E6T2.test q24 (Binary73.F2E2.boxFor q24) s
    ((![(2,1,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots25 : ∀ s : Fin 7, Binary73.E6T2.test q25 (Binary73.F2E2.boxFor q25) s
    ((![(2,1,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots26 : ∀ s : Fin 7, Binary73.E6T2.test q26 (Binary73.F2E2.boxFor q26) s
    ((![(2,1,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots27 : ∀ s : Fin 7, Binary73.E6T2.test q27 (Binary73.F2E2.boxFor q27) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(0,0,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots28 : ∀ s : Fin 7, Binary73.E6T2.test q28 (Binary73.F2E2.boxFor q28) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(0,0,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots29 : ∀ s : Fin 7, Binary73.E6T2.test q29 (Binary73.F2E2.boxFor q29) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(0,0,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots30 : ∀ s : Fin 7, Binary73.E6T2.test q30 (Binary73.F2E2.boxFor q30) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(0,0,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots31 : ∀ s : Fin 7, Binary73.E6T2.test q31 (Binary73.F2E2.boxFor q31) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass5 (q : Binary73.F2E2.Key) (hq : q ∈ block5) : Pass q := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots20 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots21 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots22 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots23 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots24 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots25 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots26 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots27 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots28 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots29 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots30 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots31 s⟩))

#check Binary73.E6T2.roots20
#check Binary73.E6T2.roots21
#check Binary73.E6T2.roots22
#check Binary73.E6T2.roots23
#check Binary73.E6T2.roots24
#check Binary73.E6T2.roots25
#check Binary73.E6T2.roots26
#check Binary73.E6T2.roots27
#check Binary73.E6T2.roots28
#check Binary73.E6T2.roots29
#check Binary73.E6T2.roots30
#check Binary73.E6T2.roots31
#check Binary73.E6T2.pass5

#print axioms Binary73.E6T2.roots20
#print axioms Binary73.E6T2.roots21
#print axioms Binary73.E6T2.roots22
#print axioms Binary73.E6T2.roots23
#print axioms Binary73.E6T2.roots24
#print axioms Binary73.E6T2.roots25
#print axioms Binary73.E6T2.roots26
#print axioms Binary73.E6T2.roots27
#print axioms Binary73.E6T2.roots28
#print axioms Binary73.E6T2.roots29
#print axioms Binary73.E6T2.roots30
#print axioms Binary73.E6T2.roots31
#print axioms Binary73.E6T2.pass5

end Binary73.E6T2

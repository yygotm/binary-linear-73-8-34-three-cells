import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysB119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots104 : ∀ s : Fin 7, Binary73.E6T2.test q104 (Binary73.F2E2.boxFor q104) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots105 : ∀ s : Fin 7, Binary73.E6T2.test q105 (Binary73.F2E2.boxFor q105) s
    ((![(2,1,9),(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots106 : ∀ s : Fin 7, Binary73.E6T2.test q106 (Binary73.F2E2.boxFor q106) s
    ((![(2,1,9),(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots107 : ∀ s : Fin 7, Binary73.E6T2.test q107 (Binary73.F2E2.boxFor q107) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots108 : ∀ s : Fin 7, Binary73.E6T2.test q108 (Binary73.F2E2.boxFor q108) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots109 : ∀ s : Fin 7, Binary73.E6T2.test q109 (Binary73.F2E2.boxFor q109) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots110 : ∀ s : Fin 7, Binary73.E6T2.test q110 (Binary73.F2E2.boxFor q110) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots111 : ∀ s : Fin 7, Binary73.E6T2.test q111 (Binary73.F2E2.boxFor q111) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots112 : ∀ s : Fin 7, Binary73.E6T2.test q112 (Binary73.F2E2.boxFor q112) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots113 : ∀ s : Fin 7, Binary73.E6T2.test q113 (Binary73.F2E2.boxFor q113) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots114 : ∀ s : Fin 7, Binary73.E6T2.test q114 (Binary73.F2E2.boxFor q114) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots115 : ∀ s : Fin 7, Binary73.E6T2.test q115 (Binary73.F2E2.boxFor q115) s
    ((![(2,1,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass8 (q : Binary73.F2E2.Key) (hq : q ∈ block8) : Pass q := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots104 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots105 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots106 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots107 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots108 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots109 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots110 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots111 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots112 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots113 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots114 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots115 s⟩))

#check Binary73.E6T2.roots104
#check Binary73.E6T2.roots105
#check Binary73.E6T2.roots106
#check Binary73.E6T2.roots107
#check Binary73.E6T2.roots108
#check Binary73.E6T2.roots109
#check Binary73.E6T2.roots110
#check Binary73.E6T2.roots111
#check Binary73.E6T2.roots112
#check Binary73.E6T2.roots113
#check Binary73.E6T2.roots114
#check Binary73.E6T2.roots115
#check Binary73.E6T2.pass8

#print axioms Binary73.E6T2.roots104
#print axioms Binary73.E6T2.roots105
#print axioms Binary73.E6T2.roots106
#print axioms Binary73.E6T2.roots107
#print axioms Binary73.E6T2.roots108
#print axioms Binary73.E6T2.roots109
#print axioms Binary73.E6T2.roots110
#print axioms Binary73.E6T2.roots111
#print axioms Binary73.E6T2.roots112
#print axioms Binary73.E6T2.roots113
#print axioms Binary73.E6T2.roots114
#print axioms Binary73.E6T2.roots115
#print axioms Binary73.E6T2.pass8

end Binary73.E6T2

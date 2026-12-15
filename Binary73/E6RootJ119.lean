import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysB119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots116 : ∀ s : Fin 7, Binary73.E6T2.test q116 (Binary73.F2E2.boxFor q116) s
    ((![(2,1,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots117 : ∀ s : Fin 7, Binary73.E6T2.test q117 (Binary73.F2E2.boxFor q117) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots118 : ∀ s : Fin 7, Binary73.E6T2.test q118 (Binary73.F2E2.boxFor q118) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots119 : ∀ s : Fin 7, Binary73.E6T2.test q119 (Binary73.F2E2.boxFor q119) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots120 : ∀ s : Fin 7, Binary73.E6T2.test q120 (Binary73.F2E2.boxFor q120) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots121 : ∀ s : Fin 7, Binary73.E6T2.test q121 (Binary73.F2E2.boxFor q121) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots122 : ∀ s : Fin 7, Binary73.E6T2.test q122 (Binary73.F2E2.boxFor q122) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots123 : ∀ s : Fin 7, Binary73.E6T2.test q123 (Binary73.F2E2.boxFor q123) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots124 : ∀ s : Fin 7, Binary73.E6T2.test q124 (Binary73.F2E2.boxFor q124) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots125 : ∀ s : Fin 7, Binary73.E6T2.test q125 (Binary73.F2E2.boxFor q125) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots126 : ∀ s : Fin 7, Binary73.E6T2.test q126 (Binary73.F2E2.boxFor q126) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots127 : ∀ s : Fin 7, Binary73.E6T2.test q127 (Binary73.F2E2.boxFor q127) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass9 (q : Binary73.F2E2.Key) (hq : q ∈ block9) : Pass q := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots116 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots117 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots118 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots119 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots120 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots121 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots122 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots123 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots124 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots125 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots126 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots127 s⟩))

#check Binary73.E6T2.roots116
#check Binary73.E6T2.roots117
#check Binary73.E6T2.roots118
#check Binary73.E6T2.roots119
#check Binary73.E6T2.roots120
#check Binary73.E6T2.roots121
#check Binary73.E6T2.roots122
#check Binary73.E6T2.roots123
#check Binary73.E6T2.roots124
#check Binary73.E6T2.roots125
#check Binary73.E6T2.roots126
#check Binary73.E6T2.roots127
#check Binary73.E6T2.pass9

#print axioms Binary73.E6T2.roots116
#print axioms Binary73.E6T2.roots117
#print axioms Binary73.E6T2.roots118
#print axioms Binary73.E6T2.roots119
#print axioms Binary73.E6T2.roots120
#print axioms Binary73.E6T2.roots121
#print axioms Binary73.E6T2.roots122
#print axioms Binary73.E6T2.roots123
#print axioms Binary73.E6T2.roots124
#print axioms Binary73.E6T2.roots125
#print axioms Binary73.E6T2.roots126
#print axioms Binary73.E6T2.roots127
#print axioms Binary73.E6T2.pass9

end Binary73.E6T2

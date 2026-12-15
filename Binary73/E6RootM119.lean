import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysB119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots152 : ∀ s : Fin 7, Binary73.E6T2.test q152 (Binary73.F2E2.boxFor q152) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots153 : ∀ s : Fin 7, Binary73.E6T2.test q153 (Binary73.F2E2.boxFor q153) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots154 : ∀ s : Fin 7, Binary73.E6T2.test q154 (Binary73.F2E2.boxFor q154) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots155 : ∀ s : Fin 7, Binary73.E6T2.test q155 (Binary73.F2E2.boxFor q155) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots156 : ∀ s : Fin 7, Binary73.E6T2.test q156 (Binary73.F2E2.boxFor q156) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots157 : ∀ s : Fin 7, Binary73.E6T2.test q157 (Binary73.F2E2.boxFor q157) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots158 : ∀ s : Fin 7, Binary73.E6T2.test q158 (Binary73.F2E2.boxFor q158) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots160 : ∀ s : Fin 7, Binary73.E6T2.test q160 (Binary73.F2E2.boxFor q160) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots162 : ∀ s : Fin 7, Binary73.E6T2.test q162 (Binary73.F2E2.boxFor q162) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots163 : ∀ s : Fin 7, Binary73.E6T2.test q163 (Binary73.F2E2.boxFor q163) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots165 : ∀ s : Fin 7, Binary73.E6T2.test q165 (Binary73.F2E2.boxFor q165) s
    ((![(2,1,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots168 : ∀ s : Fin 7, Binary73.E6T2.test q168 (Binary73.F2E2.boxFor q168) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass12 (q : Binary73.F2E2.Key) (hq : q ∈ block12) : Pass q := by
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots152 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots153 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots154 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots155 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots156 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots157 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots158 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots160 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots162 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots163 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots165 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots168 s⟩))

#check Binary73.E6T2.roots152
#check Binary73.E6T2.roots153
#check Binary73.E6T2.roots154
#check Binary73.E6T2.roots155
#check Binary73.E6T2.roots156
#check Binary73.E6T2.roots157
#check Binary73.E6T2.roots158
#check Binary73.E6T2.roots160
#check Binary73.E6T2.roots162
#check Binary73.E6T2.roots163
#check Binary73.E6T2.roots165
#check Binary73.E6T2.roots168
#check Binary73.E6T2.pass12

#print axioms Binary73.E6T2.roots152
#print axioms Binary73.E6T2.roots153
#print axioms Binary73.E6T2.roots154
#print axioms Binary73.E6T2.roots155
#print axioms Binary73.E6T2.roots156
#print axioms Binary73.E6T2.roots157
#print axioms Binary73.E6T2.roots158
#print axioms Binary73.E6T2.roots160
#print axioms Binary73.E6T2.roots162
#print axioms Binary73.E6T2.roots163
#print axioms Binary73.E6T2.roots165
#print axioms Binary73.E6T2.roots168
#print axioms Binary73.E6T2.pass12

end Binary73.E6T2

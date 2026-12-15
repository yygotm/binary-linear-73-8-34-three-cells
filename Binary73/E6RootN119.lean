import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysB119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots170 : ∀ s : Fin 7, Binary73.E6T2.test q170 (Binary73.F2E2.boxFor q170) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots171 : ∀ s : Fin 7, Binary73.E6T2.test q171 (Binary73.F2E2.boxFor q171) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots173 : ∀ s : Fin 7, Binary73.E6T2.test q173 (Binary73.F2E2.boxFor q173) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots183 : ∀ s : Fin 7, Binary73.E6T2.test q183 (Binary73.F2E2.boxFor q183) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots185 : ∀ s : Fin 7, Binary73.E6T2.test q185 (Binary73.F2E2.boxFor q185) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots187 : ∀ s : Fin 7, Binary73.E6T2.test q187 (Binary73.F2E2.boxFor q187) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots189 : ∀ s : Fin 7, Binary73.E6T2.test q189 (Binary73.F2E2.boxFor q189) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots211 : ∀ s : Fin 7, Binary73.E6T2.test q211 (Binary73.F2E2.boxFor q211) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots213 : ∀ s : Fin 7, Binary73.E6T2.test q213 (Binary73.F2E2.boxFor q213) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots219 : ∀ s : Fin 7, Binary73.E6T2.test q219 (Binary73.F2E2.boxFor q219) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots221 : ∀ s : Fin 7, Binary73.E6T2.test q221 (Binary73.F2E2.boxFor q221) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots223 : ∀ s : Fin 7, Binary73.E6T2.test q223 (Binary73.F2E2.boxFor q223) s
    ((![(2,1,13),(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass13 (q : Binary73.F2E2.Key) (hq : q ∈ block13) : Pass q := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots170 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots171 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots173 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots183 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots185 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots187 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots189 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots211 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots213 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots219 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots221 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots223 s⟩))

#check Binary73.E6T2.roots170
#check Binary73.E6T2.roots171
#check Binary73.E6T2.roots173
#check Binary73.E6T2.roots183
#check Binary73.E6T2.roots185
#check Binary73.E6T2.roots187
#check Binary73.E6T2.roots189
#check Binary73.E6T2.roots211
#check Binary73.E6T2.roots213
#check Binary73.E6T2.roots219
#check Binary73.E6T2.roots221
#check Binary73.E6T2.roots223
#check Binary73.E6T2.pass13

#print axioms Binary73.E6T2.roots170
#print axioms Binary73.E6T2.roots171
#print axioms Binary73.E6T2.roots173
#print axioms Binary73.E6T2.roots183
#print axioms Binary73.E6T2.roots185
#print axioms Binary73.E6T2.roots187
#print axioms Binary73.E6T2.roots189
#print axioms Binary73.E6T2.roots211
#print axioms Binary73.E6T2.roots213
#print axioms Binary73.E6T2.roots219
#print axioms Binary73.E6T2.roots221
#print axioms Binary73.E6T2.roots223
#print axioms Binary73.E6T2.pass13

end Binary73.E6T2

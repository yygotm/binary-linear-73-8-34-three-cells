import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysC119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots236 : ∀ s : Fin 7, Binary73.E6T2.test q236 (Binary73.F2E2.boxFor q236) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots237 : ∀ s : Fin 7, Binary73.E6T2.test q237 (Binary73.F2E2.boxFor q237) s
    ((![(2,1,13),(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots238 : ∀ s : Fin 7, Binary73.E6T2.test q238 (Binary73.F2E2.boxFor q238) s
    ((![(2,1,13),(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots240 : ∀ s : Fin 7, Binary73.E6T2.test q240 (Binary73.F2E2.boxFor q240) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots242 : ∀ s : Fin 7, Binary73.E6T2.test q242 (Binary73.F2E2.boxFor q242) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots243 : ∀ s : Fin 7, Binary73.E6T2.test q243 (Binary73.F2E2.boxFor q243) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots245 : ∀ s : Fin 7, Binary73.E6T2.test q245 (Binary73.F2E2.boxFor q245) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots248 : ∀ s : Fin 7, Binary73.E6T2.test q248 (Binary73.F2E2.boxFor q248) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots250 : ∀ s : Fin 7, Binary73.E6T2.test q250 (Binary73.F2E2.boxFor q250) s
    ((![(2,1,0),(2,1,5),(2,1,5),(1,1,0),(1,1,0),(1,1,0),(1,1,0)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots251 : ∀ s : Fin 7, Binary73.E6T2.test q251 (Binary73.F2E2.boxFor q251) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots253 : ∀ s : Fin 7, Binary73.E6T2.test q253 (Binary73.F2E2.boxFor q253) s
    ((![(2,1,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots257 : ∀ s : Fin 7, Binary73.E6T2.test q257 (Binary73.F2E2.boxFor q257) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass15 (q : Binary73.F2E2.Key) (hq : q ∈ block15) : Pass q := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots236 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots237 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots238 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots240 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots242 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots243 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots245 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots248 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots250 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots251 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots253 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots257 s⟩))

#check Binary73.E6T2.roots236
#check Binary73.E6T2.roots237
#check Binary73.E6T2.roots238
#check Binary73.E6T2.roots240
#check Binary73.E6T2.roots242
#check Binary73.E6T2.roots243
#check Binary73.E6T2.roots245
#check Binary73.E6T2.roots248
#check Binary73.E6T2.roots250
#check Binary73.E6T2.roots251
#check Binary73.E6T2.roots253
#check Binary73.E6T2.roots257
#check Binary73.E6T2.pass15

#print axioms Binary73.E6T2.roots236
#print axioms Binary73.E6T2.roots237
#print axioms Binary73.E6T2.roots238
#print axioms Binary73.E6T2.roots240
#print axioms Binary73.E6T2.roots242
#print axioms Binary73.E6T2.roots243
#print axioms Binary73.E6T2.roots245
#print axioms Binary73.E6T2.roots248
#print axioms Binary73.E6T2.roots250
#print axioms Binary73.E6T2.roots251
#print axioms Binary73.E6T2.roots253
#print axioms Binary73.E6T2.roots257
#print axioms Binary73.E6T2.pass15

end Binary73.E6T2

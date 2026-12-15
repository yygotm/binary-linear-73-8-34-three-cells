import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysC119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots224 : ∀ s : Fin 7, Binary73.E6T2.test q224 (Binary73.F2E2.boxFor q224) s
    ((![(2,1,13),(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots225 : ∀ s : Fin 7, Binary73.E6T2.test q225 (Binary73.F2E2.boxFor q225) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots226 : ∀ s : Fin 7, Binary73.E6T2.test q226 (Binary73.F2E2.boxFor q226) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots227 : ∀ s : Fin 7, Binary73.E6T2.test q227 (Binary73.F2E2.boxFor q227) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots228 : ∀ s : Fin 7, Binary73.E6T2.test q228 (Binary73.F2E2.boxFor q228) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots229 : ∀ s : Fin 7, Binary73.E6T2.test q229 (Binary73.F2E2.boxFor q229) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots230 : ∀ s : Fin 7, Binary73.E6T2.test q230 (Binary73.F2E2.boxFor q230) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots231 : ∀ s : Fin 7, Binary73.E6T2.test q231 (Binary73.F2E2.boxFor q231) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots232 : ∀ s : Fin 7, Binary73.E6T2.test q232 (Binary73.F2E2.boxFor q232) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots233 : ∀ s : Fin 7, Binary73.E6T2.test q233 (Binary73.F2E2.boxFor q233) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,5),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots234 : ∀ s : Fin 7, Binary73.E6T2.test q234 (Binary73.F2E2.boxFor q234) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,5),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots235 : ∀ s : Fin 7, Binary73.E6T2.test q235 (Binary73.F2E2.boxFor q235) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass14 (q : Binary73.F2E2.Key) (hq : q ∈ block14) : Pass q := by
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots224 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots225 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots226 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots227 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots228 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots229 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots230 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots231 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots232 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots233 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots234 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots235 s⟩))

#check Binary73.E6T2.roots224
#check Binary73.E6T2.roots225
#check Binary73.E6T2.roots226
#check Binary73.E6T2.roots227
#check Binary73.E6T2.roots228
#check Binary73.E6T2.roots229
#check Binary73.E6T2.roots230
#check Binary73.E6T2.roots231
#check Binary73.E6T2.roots232
#check Binary73.E6T2.roots233
#check Binary73.E6T2.roots234
#check Binary73.E6T2.roots235
#check Binary73.E6T2.pass14

#print axioms Binary73.E6T2.roots224
#print axioms Binary73.E6T2.roots225
#print axioms Binary73.E6T2.roots226
#print axioms Binary73.E6T2.roots227
#print axioms Binary73.E6T2.roots228
#print axioms Binary73.E6T2.roots229
#print axioms Binary73.E6T2.roots230
#print axioms Binary73.E6T2.roots231
#print axioms Binary73.E6T2.roots232
#print axioms Binary73.E6T2.roots233
#print axioms Binary73.E6T2.roots234
#print axioms Binary73.E6T2.roots235
#print axioms Binary73.E6T2.pass14

end Binary73.E6T2

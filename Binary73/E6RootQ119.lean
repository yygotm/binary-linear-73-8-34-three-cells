import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysC119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots260 : ∀ s : Fin 7, Binary73.E6T2.test q260 (Binary73.F2E2.boxFor q260) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots266 : ∀ s : Fin 7, Binary73.E6T2.test q266 (Binary73.F2E2.boxFor q266) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots270 : ∀ s : Fin 7, Binary73.E6T2.test q270 (Binary73.F2E2.boxFor q270) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots297 : ∀ s : Fin 7, Binary73.E6T2.test q297 (Binary73.F2E2.boxFor q297) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots300 : ∀ s : Fin 7, Binary73.E6T2.test q300 (Binary73.F2E2.boxFor q300) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots306 : ∀ s : Fin 7, Binary73.E6T2.test q306 (Binary73.F2E2.boxFor q306) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots310 : ∀ s : Fin 7, Binary73.E6T2.test q310 (Binary73.F2E2.boxFor q310) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots351 : ∀ s : Fin 7, Binary73.E6T2.test q351 (Binary73.F2E2.boxFor q351) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots352 : ∀ s : Fin 7, Binary73.E6T2.test q352 (Binary73.F2E2.boxFor q352) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots353 : ∀ s : Fin 7, Binary73.E6T2.test q353 (Binary73.F2E2.boxFor q353) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots354 : ∀ s : Fin 7, Binary73.E6T2.test q354 (Binary73.F2E2.boxFor q354) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots355 : ∀ s : Fin 7, Binary73.E6T2.test q355 (Binary73.F2E2.boxFor q355) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass16 (q : Binary73.F2E2.Key) (hq : q ∈ block16) : Pass q := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots260 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots266 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots270 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots297 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots300 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots306 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots310 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots351 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots352 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots353 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots354 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots355 s⟩))

#check Binary73.E6T2.roots260
#check Binary73.E6T2.roots266
#check Binary73.E6T2.roots270
#check Binary73.E6T2.roots297
#check Binary73.E6T2.roots300
#check Binary73.E6T2.roots306
#check Binary73.E6T2.roots310
#check Binary73.E6T2.roots351
#check Binary73.E6T2.roots352
#check Binary73.E6T2.roots353
#check Binary73.E6T2.roots354
#check Binary73.E6T2.roots355
#check Binary73.E6T2.pass16

#print axioms Binary73.E6T2.roots260
#print axioms Binary73.E6T2.roots266
#print axioms Binary73.E6T2.roots270
#print axioms Binary73.E6T2.roots297
#print axioms Binary73.E6T2.roots300
#print axioms Binary73.E6T2.roots306
#print axioms Binary73.E6T2.roots310
#print axioms Binary73.E6T2.roots351
#print axioms Binary73.E6T2.roots352
#print axioms Binary73.E6T2.roots353
#print axioms Binary73.E6T2.roots354
#print axioms Binary73.E6T2.roots355
#print axioms Binary73.E6T2.pass16

end Binary73.E6T2

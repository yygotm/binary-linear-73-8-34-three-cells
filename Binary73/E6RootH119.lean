import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysB119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots52 : ∀ s : Fin 7, Binary73.E6T2.test q52 (Binary73.F2E2.boxFor q52) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots55 : ∀ s : Fin 7, Binary73.E6T2.test q55 (Binary73.F2E2.boxFor q55) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots56 : ∀ s : Fin 7, Binary73.E6T2.test q56 (Binary73.F2E2.boxFor q56) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots83 : ∀ s : Fin 7, Binary73.E6T2.test q83 (Binary73.F2E2.boxFor q83) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots84 : ∀ s : Fin 7, Binary73.E6T2.test q84 (Binary73.F2E2.boxFor q84) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots87 : ∀ s : Fin 7, Binary73.E6T2.test q87 (Binary73.F2E2.boxFor q87) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots88 : ∀ s : Fin 7, Binary73.E6T2.test q88 (Binary73.F2E2.boxFor q88) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots99 : ∀ s : Fin 7, Binary73.E6T2.test q99 (Binary73.F2E2.boxFor q99) s
    ((![(2,1,13),(0,0,13),(0,0,13),(2,2,13),(2,2,13),(2,1,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots100 : ∀ s : Fin 7, Binary73.E6T2.test q100 (Binary73.F2E2.boxFor q100) s
    ((![(2,1,13),(0,0,13),(0,0,13),(2,2,13),(2,2,13),(2,1,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots101 : ∀ s : Fin 7, Binary73.E6T2.test q101 (Binary73.F2E2.boxFor q101) s
    ((![(2,1,13),(0,0,13),(0,0,13),(2,2,13),(2,2,13),(2,1,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots102 : ∀ s : Fin 7, Binary73.E6T2.test q102 (Binary73.F2E2.boxFor q102) s
    ((![(2,1,13),(0,0,13),(0,0,13),(2,2,13),(2,2,13),(2,1,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots103 : ∀ s : Fin 7, Binary73.E6T2.test q103 (Binary73.F2E2.boxFor q103) s
    ((![(2,1,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass7 (q : Binary73.F2E2.Key) (hq : q ∈ block7) : Pass q := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots52 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots55 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots56 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots83 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots84 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots87 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots88 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots99 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots100 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots101 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots102 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots103 s⟩))

#check Binary73.E6T2.roots52
#check Binary73.E6T2.roots55
#check Binary73.E6T2.roots56
#check Binary73.E6T2.roots83
#check Binary73.E6T2.roots84
#check Binary73.E6T2.roots87
#check Binary73.E6T2.roots88
#check Binary73.E6T2.roots99
#check Binary73.E6T2.roots100
#check Binary73.E6T2.roots101
#check Binary73.E6T2.roots102
#check Binary73.E6T2.roots103
#check Binary73.E6T2.pass7

#print axioms Binary73.E6T2.roots52
#print axioms Binary73.E6T2.roots55
#print axioms Binary73.E6T2.roots56
#print axioms Binary73.E6T2.roots83
#print axioms Binary73.E6T2.roots84
#print axioms Binary73.E6T2.roots87
#print axioms Binary73.E6T2.roots88
#print axioms Binary73.E6T2.roots99
#print axioms Binary73.E6T2.roots100
#print axioms Binary73.E6T2.roots101
#print axioms Binary73.E6T2.roots102
#print axioms Binary73.E6T2.roots103
#print axioms Binary73.E6T2.pass7

end Binary73.E6T2

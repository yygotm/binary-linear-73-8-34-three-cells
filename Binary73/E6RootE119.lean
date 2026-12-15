import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysA119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots0 : ∀ s : Fin 7, Binary73.E6T2.test q0 (Binary73.F2E2.boxFor q0) s
    ((![(3,1,5),(0,0,5),(3,1,5),(3,1,5),(0,0,5),(3,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots1 : ∀ s : Fin 7, Binary73.E6T2.test q1 (Binary73.F2E2.boxFor q1) s
    ((![(3,1,5),(0,0,5),(3,1,5),(3,1,5),(0,0,5),(3,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots2 : ∀ s : Fin 7, Binary73.E6T2.test q2 (Binary73.F2E2.boxFor q2) s
    ((![(3,1,9),(0,0,9),(3,1,9),(3,1,9),(0,0,9),(3,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots11 : ∀ s : Fin 7, Binary73.E6T2.test q11 (Binary73.F2E2.boxFor q11) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots12 : ∀ s : Fin 7, Binary73.E6T2.test q12 (Binary73.F2E2.boxFor q12) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots13 : ∀ s : Fin 7, Binary73.E6T2.test q13 (Binary73.F2E2.boxFor q13) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots14 : ∀ s : Fin 7, Binary73.E6T2.test q14 (Binary73.F2E2.boxFor q14) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots15 : ∀ s : Fin 7, Binary73.E6T2.test q15 (Binary73.F2E2.boxFor q15) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots16 : ∀ s : Fin 7, Binary73.E6T2.test q16 (Binary73.F2E2.boxFor q16) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots17 : ∀ s : Fin 7, Binary73.E6T2.test q17 (Binary73.F2E2.boxFor q17) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots18 : ∀ s : Fin 7, Binary73.E6T2.test q18 (Binary73.F2E2.boxFor q18) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots19 : ∀ s : Fin 7, Binary73.E6T2.test q19 (Binary73.F2E2.boxFor q19) s
    ((![(2,1,5),(0,0,5),(0,0,5),(2,2,5),(2,2,5),(2,1,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass4 (q : Binary73.F2E2.Key) (hq : q ∈ block4) : Pass q := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots0 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots1 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots2 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots11 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots12 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots13 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots14 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots15 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots16 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots17 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots18 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots19 s⟩))

#check Binary73.E6T2.roots0
#check Binary73.E6T2.roots1
#check Binary73.E6T2.roots2
#check Binary73.E6T2.roots11
#check Binary73.E6T2.roots12
#check Binary73.E6T2.roots13
#check Binary73.E6T2.roots14
#check Binary73.E6T2.roots15
#check Binary73.E6T2.roots16
#check Binary73.E6T2.roots17
#check Binary73.E6T2.roots18
#check Binary73.E6T2.roots19
#check Binary73.E6T2.pass4

#print axioms Binary73.E6T2.roots0
#print axioms Binary73.E6T2.roots1
#print axioms Binary73.E6T2.roots2
#print axioms Binary73.E6T2.roots11
#print axioms Binary73.E6T2.roots12
#print axioms Binary73.E6T2.roots13
#print axioms Binary73.E6T2.roots14
#print axioms Binary73.E6T2.roots15
#print axioms Binary73.E6T2.roots16
#print axioms Binary73.E6T2.roots17
#print axioms Binary73.E6T2.roots18
#print axioms Binary73.E6T2.roots19
#print axioms Binary73.E6T2.pass4

end Binary73.E6T2

import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysB119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots140 : ∀ s : Fin 7, Binary73.E6T2.test q140 (Binary73.F2E2.boxFor q140) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7),(0,0,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots141 : ∀ s : Fin 7, Binary73.E6T2.test q141 (Binary73.F2E2.boxFor q141) s
    ((![(2,1,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots142 : ∀ s : Fin 7, Binary73.E6T2.test q142 (Binary73.F2E2.boxFor q142) s
    ((![(2,1,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots143 : ∀ s : Fin 7, Binary73.E6T2.test q143 (Binary73.F2E2.boxFor q143) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,5),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots144 : ∀ s : Fin 7, Binary73.E6T2.test q144 (Binary73.F2E2.boxFor q144) s
    ((![(2,4,5),(0,0,5),(0,0,5),(2,1,5),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots145 : ∀ s : Fin 7, Binary73.E6T2.test q145 (Binary73.F2E2.boxFor q145) s
    ((![(2,1,9),(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots146 : ∀ s : Fin 7, Binary73.E6T2.test q146 (Binary73.F2E2.boxFor q146) s
    ((![(2,1,9),(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots147 : ∀ s : Fin 7, Binary73.E6T2.test q147 (Binary73.F2E2.boxFor q147) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots148 : ∀ s : Fin 7, Binary73.E6T2.test q148 (Binary73.F2E2.boxFor q148) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots149 : ∀ s : Fin 7, Binary73.E6T2.test q149 (Binary73.F2E2.boxFor q149) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots150 : ∀ s : Fin 7, Binary73.E6T2.test q150 (Binary73.F2E2.boxFor q150) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots151 : ∀ s : Fin 7, Binary73.E6T2.test q151 (Binary73.F2E2.boxFor q151) s
    ((![(2,1,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass11 (q : Binary73.F2E2.Key) (hq : q ∈ block11) : Pass q := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots140 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots141 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots142 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots143 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots144 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots145 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots146 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots147 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots148 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots149 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots150 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots151 s⟩))

#check Binary73.E6T2.roots140
#check Binary73.E6T2.roots141
#check Binary73.E6T2.roots142
#check Binary73.E6T2.roots143
#check Binary73.E6T2.roots144
#check Binary73.E6T2.roots145
#check Binary73.E6T2.roots146
#check Binary73.E6T2.roots147
#check Binary73.E6T2.roots148
#check Binary73.E6T2.roots149
#check Binary73.E6T2.roots150
#check Binary73.E6T2.roots151
#check Binary73.E6T2.pass11

#print axioms Binary73.E6T2.roots140
#print axioms Binary73.E6T2.roots141
#print axioms Binary73.E6T2.roots142
#print axioms Binary73.E6T2.roots143
#print axioms Binary73.E6T2.roots144
#print axioms Binary73.E6T2.roots145
#print axioms Binary73.E6T2.roots146
#print axioms Binary73.E6T2.roots147
#print axioms Binary73.E6T2.roots148
#print axioms Binary73.E6T2.roots149
#print axioms Binary73.E6T2.roots150
#print axioms Binary73.E6T2.roots151
#print axioms Binary73.E6T2.pass11

end Binary73.E6T2

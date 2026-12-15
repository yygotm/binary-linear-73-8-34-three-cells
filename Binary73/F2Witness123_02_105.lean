import Binary73.F2Roots105
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots60 : ∀ s : Fin 7, test q60 (boxFor q60) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty61 : boxFor q61 4 = [] := by decide +kernel
theorem empty62 : boxFor q62 4 = [] := by decide +kernel
theorem roots63 : ∀ s : Fin 7, test q63 (boxFor q63) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots64 : ∀ s : Fin 7, test q64 (boxFor q64) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots65 : ∀ s : Fin 7, test q65 (boxFor q65) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots66 : ∀ s : Fin 7, test q66 (boxFor q66) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots67 : ∀ s : Fin 7, test q67 (boxFor q67) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass123_6 (q : Key) (hq : q ∈ block123_6) : Pass q := by
  simp only [block123_6,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots60 s⟩))
  · exact Or.inl empty61
  · exact Or.inl empty62
  · exact Or.inr (Or.inl (fun s => ⟨_,roots63 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots64 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots65 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots66 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots67 s⟩))

#check roots60
#check empty61
#check empty62
#check roots63
#check roots64
#check roots65
#check roots66
#check roots67
#check pass123_6
#print axioms roots60
#print axioms empty61
#print axioms empty62
#print axioms roots63
#print axioms roots64
#print axioms roots65
#print axioms roots66
#print axioms roots67
#print axioms pass123_6

end Binary73.F2E4

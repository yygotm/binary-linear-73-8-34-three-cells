import Binary73.F2Roots105
import Binary73.F2Keys246_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots932 : ∀ s : Fin 7, test q932 (boxFor q932) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots933 : ∀ s : Fin 7, test q933 (boxFor q933) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots934 : ∀ s : Fin 7, test q934 (boxFor q934) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots935 : ∀ s : Fin 7, test q935 (boxFor q935) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots936 : ∀ s : Fin 7, test q936 (boxFor q936) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots937 : ∀ s : Fin 7, test q937 (boxFor q937) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots938 : ∀ s : Fin 7, test q938 (boxFor q938) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots939 : ∀ s : Fin 7, test q939 (boxFor q939) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots940 : ∀ s : Fin 7, test q940 (boxFor q940) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots941 : ∀ s : Fin 7, test q941 (boxFor q941) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass246_0 (q : Key) (hq : q ∈ block246_0) : Pass q := by
  simp only [block246_0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots932 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots933 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots934 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots935 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots936 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots937 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots938 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots939 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots940 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots941 s⟩))

theorem roots942 : ∀ s : Fin 7, test q942 (boxFor q942) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots943 : ∀ s : Fin 7, test q943 (boxFor q943) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass246_1 (q : Key) (hq : q ∈ block246_1) : Pass q := by
  simp only [block246_1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots942 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots943 s⟩))

#check roots932
#check roots933
#check roots934
#check roots935
#check roots936
#check roots937
#check roots938
#check roots939
#check roots940
#check roots941
#check pass246_0
#check roots942
#check roots943
#check pass246_1
#print axioms roots932
#print axioms roots933
#print axioms roots934
#print axioms roots935
#print axioms roots936
#print axioms roots937
#print axioms roots938
#print axioms roots939
#print axioms roots940
#print axioms roots941
#print axioms pass246_0
#print axioms roots942
#print axioms roots943
#print axioms pass246_1

end Binary73.F2E4

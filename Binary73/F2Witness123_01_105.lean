import Binary73.F2Roots105
import Binary73.F2Keys123_105

namespace Binary73.F2E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open Binary73.F2E2 (Key boxFor)
open Binary73.F2E6 (pinned choices)

theorem roots30 : ∀ s : Fin 7, test q30 (boxFor q30) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty31 : boxFor q31 4 = [] := by decide +kernel
theorem empty32 : boxFor q32 4 = [] := by decide +kernel
theorem roots33 : ∀ s : Fin 7, test q33 (boxFor q33) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots34 : ∀ s : Fin 7, test q34 (boxFor q34) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty35 : boxFor q35 4 = [] := by decide +kernel
theorem roots36 : ∀ s : Fin 7, test q36 (boxFor q36) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots37 : ∀ s : Fin 7, test q37 (boxFor q37) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots38 : ∀ s : Fin 7, test q38 (boxFor q38) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots39 : ∀ s : Fin 7, test q39 (boxFor q39) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass123_3 (q : Key) (hq : q ∈ block123_3) : Pass q := by
  simp only [block123_3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots30 s⟩))
  · exact Or.inl empty31
  · exact Or.inl empty32
  · exact Or.inr (Or.inl (fun s => ⟨_,roots33 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots34 s⟩))
  · exact Or.inl empty35
  · exact Or.inr (Or.inl (fun s => ⟨_,roots36 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots37 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots38 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots39 s⟩))

theorem roots40 : ∀ s : Fin 7, test q40 (boxFor q40) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots41 : ∀ s : Fin 7, test q41 (boxFor q41) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty42 : boxFor q42 4 = [] := by decide +kernel
theorem roots43 : ∀ s : Fin 7, test q43 (boxFor q43) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots44 : ∀ s : Fin 7, test q44 (boxFor q44) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty45 : boxFor q45 4 = [] := by decide +kernel
theorem roots46 : ∀ s : Fin 7, test q46 (boxFor q46) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots47 : ∀ s : Fin 7, test q47 (boxFor q47) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots48 : ∀ s : Fin 7, test q48 (boxFor q48) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty49 : boxFor q49 4 = [] := by decide +kernel

theorem pass123_4 (q : Key) (hq : q ∈ block123_4) : Pass q := by
  simp only [block123_4,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots40 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots41 s⟩))
  · exact Or.inl empty42
  · exact Or.inr (Or.inl (fun s => ⟨_,roots43 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots44 s⟩))
  · exact Or.inl empty45
  · exact Or.inr (Or.inl (fun s => ⟨_,roots46 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots47 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots48 s⟩))
  · exact Or.inl empty49

theorem roots50 : ∀ s : Fin 7, test q50 (boxFor q50) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots51 : ∀ s : Fin 7, test q51 (boxFor q51) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots52 : ∀ s : Fin 7, test q52 (boxFor q52) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots53 : ∀ s : Fin 7, test q53 (boxFor q53) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots54 : ∀ s : Fin 7, test q54 (boxFor q54) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots55 : ∀ s : Fin 7, test q55 (boxFor q55) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty56 : boxFor q56 4 = [] := by decide +kernel
theorem roots57 : ∀ s : Fin 7, test q57 (boxFor q57) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots58 : ∀ s : Fin 7, test q58 (boxFor q58) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots59 : ∀ s : Fin 7, test q59 (boxFor q59) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass123_5 (q : Key) (hq : q ∈ block123_5) : Pass q := by
  simp only [block123_5,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots50 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots51 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots52 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots53 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots54 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots55 s⟩))
  · exact Or.inl empty56
  · exact Or.inr (Or.inl (fun s => ⟨_,roots57 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots58 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots59 s⟩))

#check roots30
#check empty31
#check empty32
#check roots33
#check roots34
#check empty35
#check roots36
#check roots37
#check roots38
#check roots39
#check pass123_3
#check roots40
#check roots41
#check empty42
#check roots43
#check roots44
#check empty45
#check roots46
#check roots47
#check roots48
#check empty49
#check pass123_4
#check roots50
#check roots51
#check roots52
#check roots53
#check roots54
#check roots55
#check empty56
#check roots57
#check roots58
#check roots59
#check pass123_5
#print axioms roots30
#print axioms empty31
#print axioms empty32
#print axioms roots33
#print axioms roots34
#print axioms empty35
#print axioms roots36
#print axioms roots37
#print axioms roots38
#print axioms roots39
#print axioms pass123_3
#print axioms roots40
#print axioms roots41
#print axioms empty42
#print axioms roots43
#print axioms roots44
#print axioms empty45
#print axioms roots46
#print axioms roots47
#print axioms roots48
#print axioms empty49
#print axioms pass123_4
#print axioms roots50
#print axioms roots51
#print axioms roots52
#print axioms roots53
#print axioms roots54
#print axioms roots55
#print axioms empty56
#print axioms roots57
#print axioms roots58
#print axioms roots59
#print axioms pass123_5

end Binary73.F2E4

import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysA119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem empty53 : Binary73.F2E2.boxFor q53 4 = [] := by decide +kernel
theorem empty54 : Binary73.F2E2.boxFor q54 4 = [] := by decide +kernel
theorem empty57 : Binary73.F2E2.boxFor q57 4 = [] := by decide +kernel
theorem empty58 : Binary73.F2E2.boxFor q58 4 = [] := by decide +kernel
theorem empty59 : Binary73.F2E2.boxFor q59 4 = [] := by decide +kernel
theorem empty60 : Binary73.F2E2.boxFor q60 4 = [] := by decide +kernel
theorem empty61 : Binary73.F2E2.boxFor q61 4 = [] := by decide +kernel
theorem empty62 : Binary73.F2E2.boxFor q62 4 = [] := by decide +kernel
theorem empty65 : Binary73.F2E2.boxFor q65 4 = [] := by decide +kernel
theorem empty66 : Binary73.F2E2.boxFor q66 4 = [] := by decide +kernel
theorem empty69 : Binary73.F2E2.boxFor q69 4 = [] := by decide +kernel
theorem empty70 : Binary73.F2E2.boxFor q70 4 = [] := by decide +kernel
theorem empty71 : Binary73.F2E2.boxFor q71 4 = [] := by decide +kernel
theorem empty72 : Binary73.F2E2.boxFor q72 4 = [] := by decide +kernel
theorem empty73 : Binary73.F2E2.boxFor q73 4 = [] := by decide +kernel
theorem empty74 : Binary73.F2E2.boxFor q74 4 = [] := by decide +kernel
theorem empty75 : Binary73.F2E2.boxFor q75 4 = [] := by decide +kernel
theorem empty76 : Binary73.F2E2.boxFor q76 4 = [] := by decide +kernel
theorem empty77 : Binary73.F2E2.boxFor q77 4 = [] := by decide +kernel
theorem empty78 : Binary73.F2E2.boxFor q78 4 = [] := by decide +kernel
theorem empty85 : Binary73.F2E2.boxFor q85 4 = [] := by decide +kernel
theorem empty86 : Binary73.F2E2.boxFor q86 4 = [] := by decide +kernel
theorem empty89 : Binary73.F2E2.boxFor q89 4 = [] := by decide +kernel
theorem empty90 : Binary73.F2E2.boxFor q90 4 = [] := by decide +kernel
theorem empty91 : Binary73.F2E2.boxFor q91 4 = [] := by decide +kernel

theorem pass0 (q : Binary73.F2E2.Key) (hq : q ∈ block0) : Pass q := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty53
  · exact Or.inl empty54
  · exact Or.inl empty57
  · exact Or.inl empty58
  · exact Or.inl empty59
  · exact Or.inl empty60
  · exact Or.inl empty61
  · exact Or.inl empty62
  · exact Or.inl empty65
  · exact Or.inl empty66
  · exact Or.inl empty69
  · exact Or.inl empty70
  · exact Or.inl empty71
  · exact Or.inl empty72
  · exact Or.inl empty73
  · exact Or.inl empty74
  · exact Or.inl empty75
  · exact Or.inl empty76
  · exact Or.inl empty77
  · exact Or.inl empty78
  · exact Or.inl empty85
  · exact Or.inl empty86
  · exact Or.inl empty89
  · exact Or.inl empty90
  · exact Or.inl empty91

#check Binary73.E6T2.empty53
#check Binary73.E6T2.empty54
#check Binary73.E6T2.empty57
#check Binary73.E6T2.empty58
#check Binary73.E6T2.empty59
#check Binary73.E6T2.empty60
#check Binary73.E6T2.empty61
#check Binary73.E6T2.empty62
#check Binary73.E6T2.empty65
#check Binary73.E6T2.empty66
#check Binary73.E6T2.empty69
#check Binary73.E6T2.empty70
#check Binary73.E6T2.empty71
#check Binary73.E6T2.empty72
#check Binary73.E6T2.empty73
#check Binary73.E6T2.empty74
#check Binary73.E6T2.empty75
#check Binary73.E6T2.empty76
#check Binary73.E6T2.empty77
#check Binary73.E6T2.empty78
#check Binary73.E6T2.empty85
#check Binary73.E6T2.empty86
#check Binary73.E6T2.empty89
#check Binary73.E6T2.empty90
#check Binary73.E6T2.empty91
#check Binary73.E6T2.pass0

#print axioms Binary73.E6T2.empty53
#print axioms Binary73.E6T2.empty54
#print axioms Binary73.E6T2.empty57
#print axioms Binary73.E6T2.empty58
#print axioms Binary73.E6T2.empty59
#print axioms Binary73.E6T2.empty60
#print axioms Binary73.E6T2.empty61
#print axioms Binary73.E6T2.empty62
#print axioms Binary73.E6T2.empty65
#print axioms Binary73.E6T2.empty66
#print axioms Binary73.E6T2.empty69
#print axioms Binary73.E6T2.empty70
#print axioms Binary73.E6T2.empty71
#print axioms Binary73.E6T2.empty72
#print axioms Binary73.E6T2.empty73
#print axioms Binary73.E6T2.empty74
#print axioms Binary73.E6T2.empty75
#print axioms Binary73.E6T2.empty76
#print axioms Binary73.E6T2.empty77
#print axioms Binary73.E6T2.empty78
#print axioms Binary73.E6T2.empty85
#print axioms Binary73.E6T2.empty86
#print axioms Binary73.E6T2.empty89
#print axioms Binary73.E6T2.empty90
#print axioms Binary73.E6T2.empty91
#print axioms Binary73.E6T2.pass0

end Binary73.E6T2

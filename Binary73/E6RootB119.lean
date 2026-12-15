import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysA119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem empty92 : Binary73.F2E2.boxFor q92 4 = [] := by decide +kernel
theorem empty93 : Binary73.F2E2.boxFor q93 4 = [] := by decide +kernel
theorem empty94 : Binary73.F2E2.boxFor q94 4 = [] := by decide +kernel
theorem empty184 : Binary73.F2E2.boxFor q184 4 = [] := by decide +kernel
theorem empty186 : Binary73.F2E2.boxFor q186 4 = [] := by decide +kernel
theorem empty188 : Binary73.F2E2.boxFor q188 4 = [] := by decide +kernel
theorem empty190 : Binary73.F2E2.boxFor q190 4 = [] := by decide +kernel
theorem empty191 : Binary73.F2E2.boxFor q191 4 = [] := by decide +kernel
theorem empty192 : Binary73.F2E2.boxFor q192 4 = [] := by decide +kernel
theorem empty193 : Binary73.F2E2.boxFor q193 4 = [] := by decide +kernel
theorem empty194 : Binary73.F2E2.boxFor q194 4 = [] := by decide +kernel
theorem empty196 : Binary73.F2E2.boxFor q196 4 = [] := by decide +kernel
theorem empty198 : Binary73.F2E2.boxFor q198 4 = [] := by decide +kernel
theorem empty199 : Binary73.F2E2.boxFor q199 4 = [] := by decide +kernel
theorem empty200 : Binary73.F2E2.boxFor q200 4 = [] := by decide +kernel
theorem empty201 : Binary73.F2E2.boxFor q201 4 = [] := by decide +kernel
theorem empty202 : Binary73.F2E2.boxFor q202 4 = [] := by decide +kernel
theorem empty204 : Binary73.F2E2.boxFor q204 4 = [] := by decide +kernel
theorem empty206 : Binary73.F2E2.boxFor q206 4 = [] := by decide +kernel
theorem empty207 : Binary73.F2E2.boxFor q207 4 = [] := by decide +kernel
theorem empty208 : Binary73.F2E2.boxFor q208 4 = [] := by decide +kernel
theorem empty209 : Binary73.F2E2.boxFor q209 4 = [] := by decide +kernel
theorem empty210 : Binary73.F2E2.boxFor q210 4 = [] := by decide +kernel
theorem empty212 : Binary73.F2E2.boxFor q212 4 = [] := by decide +kernel
theorem empty214 : Binary73.F2E2.boxFor q214 4 = [] := by decide +kernel

theorem pass1 (q : Binary73.F2E2.Key) (hq : q ∈ block1) : Pass q := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty92
  · exact Or.inl empty93
  · exact Or.inl empty94
  · exact Or.inl empty184
  · exact Or.inl empty186
  · exact Or.inl empty188
  · exact Or.inl empty190
  · exact Or.inl empty191
  · exact Or.inl empty192
  · exact Or.inl empty193
  · exact Or.inl empty194
  · exact Or.inl empty196
  · exact Or.inl empty198
  · exact Or.inl empty199
  · exact Or.inl empty200
  · exact Or.inl empty201
  · exact Or.inl empty202
  · exact Or.inl empty204
  · exact Or.inl empty206
  · exact Or.inl empty207
  · exact Or.inl empty208
  · exact Or.inl empty209
  · exact Or.inl empty210
  · exact Or.inl empty212
  · exact Or.inl empty214

#check Binary73.E6T2.empty92
#check Binary73.E6T2.empty93
#check Binary73.E6T2.empty94
#check Binary73.E6T2.empty184
#check Binary73.E6T2.empty186
#check Binary73.E6T2.empty188
#check Binary73.E6T2.empty190
#check Binary73.E6T2.empty191
#check Binary73.E6T2.empty192
#check Binary73.E6T2.empty193
#check Binary73.E6T2.empty194
#check Binary73.E6T2.empty196
#check Binary73.E6T2.empty198
#check Binary73.E6T2.empty199
#check Binary73.E6T2.empty200
#check Binary73.E6T2.empty201
#check Binary73.E6T2.empty202
#check Binary73.E6T2.empty204
#check Binary73.E6T2.empty206
#check Binary73.E6T2.empty207
#check Binary73.E6T2.empty208
#check Binary73.E6T2.empty209
#check Binary73.E6T2.empty210
#check Binary73.E6T2.empty212
#check Binary73.E6T2.empty214
#check Binary73.E6T2.pass1

#print axioms Binary73.E6T2.empty92
#print axioms Binary73.E6T2.empty93
#print axioms Binary73.E6T2.empty94
#print axioms Binary73.E6T2.empty184
#print axioms Binary73.E6T2.empty186
#print axioms Binary73.E6T2.empty188
#print axioms Binary73.E6T2.empty190
#print axioms Binary73.E6T2.empty191
#print axioms Binary73.E6T2.empty192
#print axioms Binary73.E6T2.empty193
#print axioms Binary73.E6T2.empty194
#print axioms Binary73.E6T2.empty196
#print axioms Binary73.E6T2.empty198
#print axioms Binary73.E6T2.empty199
#print axioms Binary73.E6T2.empty200
#print axioms Binary73.E6T2.empty201
#print axioms Binary73.E6T2.empty202
#print axioms Binary73.E6T2.empty204
#print axioms Binary73.E6T2.empty206
#print axioms Binary73.E6T2.empty207
#print axioms Binary73.E6T2.empty208
#print axioms Binary73.E6T2.empty209
#print axioms Binary73.E6T2.empty210
#print axioms Binary73.E6T2.empty212
#print axioms Binary73.E6T2.empty214
#print axioms Binary73.E6T2.pass1

end Binary73.E6T2

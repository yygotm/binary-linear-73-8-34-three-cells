import Binary73.F2Roots104

namespace Binary73.F2E5
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

open F2E2 (Key boxFor)
open F2E6 (pinned choices)

theorem roots170 : ∀ s : Fin 7, test q170 (boxFor q170) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots171 : ∀ s : Fin 7, test q171 (boxFor q171) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots172 : ∀ s : Fin 7, test q172 (boxFor q172) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots173 : ∀ s : Fin 7, test q173 (boxFor q173) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots174 : ∀ s : Fin 7, test q174 (boxFor q174) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots175 : ∀ s : Fin 7, test q175 (boxFor q175) s
    ((![Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF,Route.fromE 5,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots176 : ∀ s : Fin 7, test q176 (boxFor q176) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots177 : ∀ s : Fin 7, test q177 (boxFor q177) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots178 : ∀ s : Fin 7, test q178 (boxFor q178) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots179 : ∀ s : Fin 7, test q179 (boxFor q179) s
    ((![Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF,Route.fromE 13,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass17 (q : Key) (hq : q ∈ block17) : Pass q := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots170 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots171 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots172 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots173 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots174 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots175 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots176 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots177 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots178 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots179 s⟩))

theorem roots180 : ∀ s : Fin 7, test q180 (boxFor q180) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots181 : ∀ s : Fin 7, test q181 (boxFor q181) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots182 : ∀ s : Fin 7, test q182 (boxFor q182) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots183 : ∀ s : Fin 7, test q183 (boxFor q183) s
    ((![Route.fromF,Route.fromE 1,Route.fromF,Route.ue 1,Route.fromF,Route.ue 1,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots184 : ∀ s : Fin 7, test q184 (boxFor q184) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots185 : ∀ s : Fin 7, test q185 (boxFor q185) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots186 : ∀ s : Fin 7, test q186 (boxFor q186) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots187 : ∀ s : Fin 7, test q187 (boxFor q187) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots188 : ∀ s : Fin 7, test q188 (boxFor q188) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots189 : ∀ s : Fin 7, test q189 (boxFor q189) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass18 (q : Key) (hq : q ∈ block18) : Pass q := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots180 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots181 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots182 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots183 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots184 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots185 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots186 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots187 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots188 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots189 s⟩))

theorem roots190 : ∀ s : Fin 7, test q190 (boxFor q190) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots191 : ∀ s : Fin 7, test q191 (boxFor q191) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots192 : ∀ s : Fin 7, test q192 (boxFor q192) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots193 : ∀ s : Fin 7, test q193 (boxFor q193) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots194 : ∀ s : Fin 7, test q194 (boxFor q194) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots195 : ∀ s : Fin 7, test q195 (boxFor q195) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots196 : ∀ s : Fin 7, test q196 (boxFor q196) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots197 : ∀ s : Fin 7, test q197 (boxFor q197) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots198 : ∀ s : Fin 7, test q198 (boxFor q198) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots199 : ∀ s : Fin 7, test q199 (boxFor q199) s
    ((![Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3,Route.fromE 3] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass19 (q : Key) (hq : q ∈ block19) : Pass q := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots190 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots191 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots192 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots193 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots194 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots195 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots196 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots197 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots198 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots199 s⟩))


#check roots170
#check roots171
#check roots172
#check roots173
#check roots174
#check roots175
#check roots176
#check roots177
#check roots178
#check roots179
#check pass17
#check roots180
#check roots181
#check roots182
#check roots183
#check roots184
#check roots185
#check roots186
#check roots187
#check roots188
#check roots189
#check pass18
#check roots190
#check roots191
#check roots192
#check roots193
#check roots194
#check roots195
#check roots196
#check roots197
#check roots198
#check roots199
#check pass19
#print axioms roots170
#print axioms roots171
#print axioms roots172
#print axioms roots173
#print axioms roots174
#print axioms roots175
#print axioms roots176
#print axioms roots177
#print axioms roots178
#print axioms roots179
#print axioms pass17
#print axioms roots180
#print axioms roots181
#print axioms roots182
#print axioms roots183
#print axioms roots184
#print axioms roots185
#print axioms roots186
#print axioms roots187
#print axioms roots188
#print axioms roots189
#print axioms pass18
#print axioms roots190
#print axioms roots191
#print axioms roots192
#print axioms roots193
#print axioms roots194
#print axioms roots195
#print axioms roots196
#print axioms roots197
#print axioms roots198
#print axioms roots199
#print axioms pass19

end Binary73.F2E5

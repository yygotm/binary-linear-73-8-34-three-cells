import Binary73.F2Roots103

namespace Binary73.F2E6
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

theorem roots160 : ∀ s : Fin 7, test q160 (boxFor q160) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots161 : ∀ s : Fin 7, test q161 (boxFor q161) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots162 : ∀ s : Fin 7, test q162 (boxFor q162) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots163 : ∀ s : Fin 7, test q163 (boxFor q163) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots164 : ∀ s : Fin 7, test q164 (boxFor q164) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots165 : ∀ s : Fin 7, test q165 (boxFor q165) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots166 : ∀ s : Fin 7, test q166 (boxFor q166) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots167 : ∀ s : Fin 7, test q167 (boxFor q167) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots168 : ∀ s : Fin 7, test q168 (boxFor q168) s
    ((![Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty169 : boxFor q169 4 = [] := by decide +kernel

theorem pass16 (q : Key) (hq : q ∈ block16) : Pass q := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots160 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots161 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots162 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots163 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots164 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots165 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots166 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots167 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots168 s⟩))
  · exact Or.inl empty169

theorem roots170 : ∀ s : Fin 7, test q170 (boxFor q170) s
    ((![Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty171 : boxFor q171 4 = [] := by decide +kernel
theorem roots172 : ∀ s : Fin 7, test q172 (boxFor q172) s
    ((![Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty173 : boxFor q173 4 = [] := by decide +kernel
theorem roots174 : ∀ s : Fin 7, test q174 (boxFor q174) s
    ((![Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4,Route.fromE 4] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty175 : boxFor q175 4 = [] := by decide +kernel
theorem roots176 : ∀ s : Fin 7, test q176 (boxFor q176) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots177 : ∀ s : Fin 7, test q177 (boxFor q177) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots178 : ∀ s : Fin 7, test q178 (boxFor q178) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots179 : ∀ s : Fin 7, test q179 (boxFor q179) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass17 (q : Key) (hq : q ∈ block17) : Pass q := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots170 s⟩))
  · exact Or.inl empty171
  · exact Or.inr (Or.inl (fun s => ⟨_,roots172 s⟩))
  · exact Or.inl empty173
  · exact Or.inr (Or.inl (fun s => ⟨_,roots174 s⟩))
  · exact Or.inl empty175
  · exact Or.inr (Or.inl (fun s => ⟨_,roots176 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots177 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots178 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots179 s⟩))

theorem roots180 : ∀ s : Fin 7, test q180 (boxFor q180) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots181 : ∀ s : Fin 7, test q181 (boxFor q181) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots182 : ∀ s : Fin 7, test q182 (boxFor q182) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots183 : ∀ s : Fin 7, test q183 (boxFor q183) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots184 : ∀ s : Fin 7, test q184 (boxFor q184) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots185 : ∀ s : Fin 7, test q185 (boxFor q185) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots186 : ∀ s : Fin 7, test q186 (boxFor q186) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots187 : ∀ s : Fin 7, test q187 (boxFor q187) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots188 : ∀ s : Fin 7, test q188 (boxFor q188) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots189 : ∀ s : Fin 7, test q189 (boxFor q189) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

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


#check roots160
#check roots161
#check roots162
#check roots163
#check roots164
#check roots165
#check roots166
#check roots167
#check roots168
#check empty169
#check pass16
#check roots170
#check empty171
#check roots172
#check empty173
#check roots174
#check empty175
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
#print axioms roots160
#print axioms roots161
#print axioms roots162
#print axioms roots163
#print axioms roots164
#print axioms roots165
#print axioms roots166
#print axioms roots167
#print axioms roots168
#print axioms empty169
#print axioms pass16
#print axioms roots170
#print axioms empty171
#print axioms roots172
#print axioms empty173
#print axioms roots174
#print axioms empty175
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

end Binary73.F2E6

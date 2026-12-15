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

theorem roots140 : ∀ s : Fin 7, test q140 (boxFor q140) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots141 : ∀ s : Fin 7, test q141 (boxFor q141) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots142 : ∀ s : Fin 7, test q142 (boxFor q142) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots143 : ∀ s : Fin 7, test q143 (boxFor q143) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots144 : ∀ s : Fin 7, test q144 (boxFor q144) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots145 : ∀ s : Fin 7, test q145 (boxFor q145) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots146 : ∀ s : Fin 7, test q146 (boxFor q146) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots147 : ∀ s : Fin 7, test q147 (boxFor q147) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.ue 13,Route.fromE 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty148 : boxFor q148 4 = [] := by decide +kernel
theorem empty149 : boxFor q149 4 = [] := by decide +kernel

theorem pass14 (q : Key) (hq : q ∈ block14) : Pass q := by
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots140 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots141 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots142 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots143 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots144 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots145 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots146 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots147 s⟩))
  · exact Or.inl empty148
  · exact Or.inl empty149

theorem empty150 : boxFor q150 4 = [] := by decide +kernel
theorem empty151 : boxFor q151 4 = [] := by decide +kernel
theorem empty152 : boxFor q152 4 = [] := by decide +kernel
theorem empty153 : boxFor q153 4 = [] := by decide +kernel
theorem empty154 : boxFor q154 4 = [] := by decide +kernel
theorem empty155 : boxFor q155 4 = [] := by decide +kernel
theorem empty156 : boxFor q156 4 = [] := by decide +kernel
theorem empty157 : boxFor q157 4 = [] := by decide +kernel
theorem empty158 : boxFor q158 4 = [] := by decide +kernel
theorem empty159 : boxFor q159 4 = [] := by decide +kernel

theorem pass15 (q : Key) (hq : q ∈ block15) : Pass q := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl empty150
  · exact Or.inl empty151
  · exact Or.inl empty152
  · exact Or.inl empty153
  · exact Or.inl empty154
  · exact Or.inl empty155
  · exact Or.inl empty156
  · exact Or.inl empty157
  · exact Or.inl empty158
  · exact Or.inl empty159

theorem roots160 : ∀ s : Fin 7, test q160 (boxFor q160) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots161 : ∀ s : Fin 7, test q161 (boxFor q161) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots162 : ∀ s : Fin 7, test q162 (boxFor q162) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 0 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots163 : ∀ s : Fin 7, test q163 (boxFor q163) s
    ((![Route.ue 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 4 5,Route.fromE 5,Route.fe 0 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots164 : ∀ s : Fin 7, test q164 (boxFor q164) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots165 : ∀ s : Fin 7, test q165 (boxFor q165) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots166 : ∀ s : Fin 7, test q166 (boxFor q166) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots167 : ∀ s : Fin 7, test q167 (boxFor q167) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fe 4 13,Route.fromE 13,Route.fe 4 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots168 : ∀ s : Fin 7, test q168 (boxFor q168) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots169 : ∀ s : Fin 7, test q169 (boxFor q169) s
    ((![Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF,Route.fromE 9,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel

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
  · exact Or.inr (Or.inl (fun s => ⟨_,roots169 s⟩))


#check roots140
#check roots141
#check roots142
#check roots143
#check roots144
#check roots145
#check roots146
#check roots147
#check empty148
#check empty149
#check pass14
#check empty150
#check empty151
#check empty152
#check empty153
#check empty154
#check empty155
#check empty156
#check empty157
#check empty158
#check empty159
#check pass15
#check roots160
#check roots161
#check roots162
#check roots163
#check roots164
#check roots165
#check roots166
#check roots167
#check roots168
#check roots169
#check pass16
#print axioms roots140
#print axioms roots141
#print axioms roots142
#print axioms roots143
#print axioms roots144
#print axioms roots145
#print axioms roots146
#print axioms roots147
#print axioms empty148
#print axioms empty149
#print axioms pass14
#print axioms empty150
#print axioms empty151
#print axioms empty152
#print axioms empty153
#print axioms empty154
#print axioms empty155
#print axioms empty156
#print axioms empty157
#print axioms empty158
#print axioms empty159
#print axioms pass15
#print axioms roots160
#print axioms roots161
#print axioms roots162
#print axioms roots163
#print axioms roots164
#print axioms roots165
#print axioms roots166
#print axioms roots167
#print axioms roots168
#print axioms roots169
#print axioms pass16

end Binary73.F2E5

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

theorem roots130 : ∀ s : Fin 7, test q130 (boxFor q130) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots131 : ∀ s : Fin 7, test q131 (boxFor q131) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots132 : ∀ s : Fin 7, test q132 (boxFor q132) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots133 : ∀ s : Fin 7, test q133 (boxFor q133) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots134 : ∀ s : Fin 7, test q134 (boxFor q134) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots135 : ∀ s : Fin 7, test q135 (boxFor q135) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots136 : ∀ s : Fin 7, test q136 (boxFor q136) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots137 : ∀ s : Fin 7, test q137 (boxFor q137) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots138 : ∀ s : Fin 7, test q138 (boxFor q138) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots139 : ∀ s : Fin 7, test q139 (boxFor q139) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass13 (q : Key) (hq : q ∈ block13) : Pass q := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots130 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots131 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots132 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots133 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots134 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots135 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots136 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots137 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots138 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots139 s⟩))

theorem roots140 : ∀ s : Fin 7, test q140 (boxFor q140) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots141 : ∀ s : Fin 7, test q141 (boxFor q141) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots142 : ∀ s : Fin 7, test q142 (boxFor q142) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots143 : ∀ s : Fin 7, test q143 (boxFor q143) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots144 : ∀ s : Fin 7, test q144 (boxFor q144) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots145 : ∀ s : Fin 7, test q145 (boxFor q145) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots146 : ∀ s : Fin 7, test q146 (boxFor q146) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots147 : ∀ s : Fin 7, test q147 (boxFor q147) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots148 : ∀ s : Fin 7, test q148 (boxFor q148) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots149 : ∀ s : Fin 7, test q149 (boxFor q149) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel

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
  · exact Or.inr (Or.inl (fun s => ⟨_,roots148 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots149 s⟩))

theorem roots150 : ∀ s : Fin 7, test q150 (boxFor q150) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots151 : ∀ s : Fin 7, test q151 (boxFor q151) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots152 : ∀ s : Fin 7, test q152 (boxFor q152) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots153 : ∀ s : Fin 7, test q153 (boxFor q153) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots154 : ∀ s : Fin 7, test q154 (boxFor q154) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots155 : ∀ s : Fin 7, test q155 (boxFor q155) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots156 : ∀ s : Fin 7, test q156 (boxFor q156) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots157 : ∀ s : Fin 7, test q157 (boxFor q157) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots158 : ∀ s : Fin 7, test q158 (boxFor q158) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots159 : ∀ s : Fin 7, test q159 (boxFor q159) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass15 (q : Key) (hq : q ∈ block15) : Pass q := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots150 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots151 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots152 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots153 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots154 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots155 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots156 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots157 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots158 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots159 s⟩))


#check roots130
#check roots131
#check roots132
#check roots133
#check roots134
#check roots135
#check roots136
#check roots137
#check roots138
#check roots139
#check pass13
#check roots140
#check roots141
#check roots142
#check roots143
#check roots144
#check roots145
#check roots146
#check roots147
#check roots148
#check roots149
#check pass14
#check roots150
#check roots151
#check roots152
#check roots153
#check roots154
#check roots155
#check roots156
#check roots157
#check roots158
#check roots159
#check pass15
#print axioms roots130
#print axioms roots131
#print axioms roots132
#print axioms roots133
#print axioms roots134
#print axioms roots135
#print axioms roots136
#print axioms roots137
#print axioms roots138
#print axioms roots139
#print axioms pass13
#print axioms roots140
#print axioms roots141
#print axioms roots142
#print axioms roots143
#print axioms roots144
#print axioms roots145
#print axioms roots146
#print axioms roots147
#print axioms roots148
#print axioms roots149
#print axioms pass14
#print axioms roots150
#print axioms roots151
#print axioms roots152
#print axioms roots153
#print axioms roots154
#print axioms roots155
#print axioms roots156
#print axioms roots157
#print axioms roots158
#print axioms roots159
#print axioms pass15

end Binary73.F2E6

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

theorem roots200 : ∀ s : Fin 7, test q200 (boxFor q200) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots201 : ∀ s : Fin 7, test q201 (boxFor q201) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots202 : ∀ s : Fin 7, test q202 (boxFor q202) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots203 : ∀ s : Fin 7, test q203 (boxFor q203) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots204 : ∀ s : Fin 7, test q204 (boxFor q204) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots205 : ∀ s : Fin 7, test q205 (boxFor q205) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots206 : ∀ s : Fin 7, test q206 (boxFor q206) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots207 : ∀ s : Fin 7, test q207 (boxFor q207) s
    ((![Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15,Route.fromE 15] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots208 : ∀ s : Fin 7, test q208 (boxFor q208) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots209 : ∀ s : Fin 7, test q209 (boxFor q209) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass20 (q : Key) (hq : q ∈ block20) : Pass q := by
  simp only [block20,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots200 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots201 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots202 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots203 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots204 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots205 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots206 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots207 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots208 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots209 s⟩))

theorem roots210 : ∀ s : Fin 7, test q210 (boxFor q210) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots211 : ∀ s : Fin 7, test q211 (boxFor q211) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots212 : ∀ s : Fin 7, test q212 (boxFor q212) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots213 : ∀ s : Fin 7, test q213 (boxFor q213) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots214 : ∀ s : Fin 7, test q214 (boxFor q214) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots215 : ∀ s : Fin 7, test q215 (boxFor q215) s
    ((![Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7,Route.fromE 7] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots216 : ∀ s : Fin 7, test q216 (boxFor q216) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots217 : ∀ s : Fin 7, test q217 (boxFor q217) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots218 : ∀ s : Fin 7, test q218 (boxFor q218) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots219 : ∀ s : Fin 7, test q219 (boxFor q219) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass21 (q : Key) (hq : q ∈ block21) : Pass q := by
  simp only [block21,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots210 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots211 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots212 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots213 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots214 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots215 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots216 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots217 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots218 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots219 s⟩))

theorem roots220 : ∀ s : Fin 7, test q220 (boxFor q220) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots221 : ∀ s : Fin 7, test q221 (boxFor q221) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots222 : ∀ s : Fin 7, test q222 (boxFor q222) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots223 : ∀ s : Fin 7, test q223 (boxFor q223) s
    ((![Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11,Route.fromE 11] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots224 : ∀ s : Fin 7, test q224 (boxFor q224) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots225 : ∀ s : Fin 7, test q225 (boxFor q225) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots226 : ∀ s : Fin 7, test q226 (boxFor q226) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots227 : ∀ s : Fin 7, test q227 (boxFor q227) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots228 : ∀ s : Fin 7, test q228 (boxFor q228) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots229 : ∀ s : Fin 7, test q229 (boxFor q229) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass22 (q : Key) (hq : q ∈ block22) : Pass q := by
  simp only [block22,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots220 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots221 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots222 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots223 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots224 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots225 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots226 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots227 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots228 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots229 s⟩))


#check roots200
#check roots201
#check roots202
#check roots203
#check roots204
#check roots205
#check roots206
#check roots207
#check roots208
#check roots209
#check pass20
#check roots210
#check roots211
#check roots212
#check roots213
#check roots214
#check roots215
#check roots216
#check roots217
#check roots218
#check roots219
#check pass21
#check roots220
#check roots221
#check roots222
#check roots223
#check roots224
#check roots225
#check roots226
#check roots227
#check roots228
#check roots229
#check pass22
#print axioms roots200
#print axioms roots201
#print axioms roots202
#print axioms roots203
#print axioms roots204
#print axioms roots205
#print axioms roots206
#print axioms roots207
#print axioms roots208
#print axioms roots209
#print axioms pass20
#print axioms roots210
#print axioms roots211
#print axioms roots212
#print axioms roots213
#print axioms roots214
#print axioms roots215
#print axioms roots216
#print axioms roots217
#print axioms roots218
#print axioms roots219
#print axioms pass21
#print axioms roots220
#print axioms roots221
#print axioms roots222
#print axioms roots223
#print axioms roots224
#print axioms roots225
#print axioms roots226
#print axioms roots227
#print axioms roots228
#print axioms roots229
#print axioms pass22

end Binary73.F2E5

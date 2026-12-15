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

theorem roots230 : ∀ s : Fin 7, test q230 (boxFor q230) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots231 : ∀ s : Fin 7, test q231 (boxFor q231) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots232 : ∀ s : Fin 7, test q232 (boxFor q232) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots233 : ∀ s : Fin 7, test q233 (boxFor q233) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots234 : ∀ s : Fin 7, test q234 (boxFor q234) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots235 : ∀ s : Fin 7, test q235 (boxFor q235) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots236 : ∀ s : Fin 7, test q236 (boxFor q236) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots237 : ∀ s : Fin 7, test q237 (boxFor q237) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots238 : ∀ s : Fin 7, test q238 (boxFor q238) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots239 : ∀ s : Fin 7, test q239 (boxFor q239) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass23 (q : Key) (hq : q ∈ block23) : Pass q := by
  simp only [block23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots230 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots231 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots232 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots233 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots234 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots235 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots236 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots237 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots238 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots239 s⟩))

theorem roots240 : ∀ s : Fin 7, test q240 (boxFor q240) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots241 : ∀ s : Fin 7, test q241 (boxFor q241) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots242 : ∀ s : Fin 7, test q242 (boxFor q242) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots243 : ∀ s : Fin 7, test q243 (boxFor q243) s
    ((![Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.fromE 6,Route.ue 6] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots244 : ∀ s : Fin 7, test q244 (boxFor q244) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots245 : ∀ s : Fin 7, test q245 (boxFor q245) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots246 : ∀ s : Fin 7, test q246 (boxFor q246) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots247 : ∀ s : Fin 7, test q247 (boxFor q247) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots248 : ∀ s : Fin 7, test q248 (boxFor q248) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots249 : ∀ s : Fin 7, test q249 (boxFor q249) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass24 (q : Key) (hq : q ∈ block24) : Pass q := by
  simp only [block24,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots240 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots241 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots242 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots243 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots244 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots245 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots246 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots247 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots248 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots249 s⟩))

theorem roots250 : ∀ s : Fin 7, test q250 (boxFor q250) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots251 : ∀ s : Fin 7, test q251 (boxFor q251) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots252 : ∀ s : Fin 7, test q252 (boxFor q252) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots253 : ∀ s : Fin 7, test q253 (boxFor q253) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots254 : ∀ s : Fin 7, test q254 (boxFor q254) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots255 : ∀ s : Fin 7, test q255 (boxFor q255) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.ue 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots256 : ∀ s : Fin 7, test q256 (boxFor q256) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots257 : ∀ s : Fin 7, test q257 (boxFor q257) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots258 : ∀ s : Fin 7, test q258 (boxFor q258) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots259 : ∀ s : Fin 7, test q259 (boxFor q259) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass25 (q : Key) (hq : q ∈ block25) : Pass q := by
  simp only [block25,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots250 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots251 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots252 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots253 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots254 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots255 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots256 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots257 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots258 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots259 s⟩))


#check roots230
#check roots231
#check roots232
#check roots233
#check roots234
#check roots235
#check roots236
#check roots237
#check roots238
#check roots239
#check pass23
#check roots240
#check roots241
#check roots242
#check roots243
#check roots244
#check roots245
#check roots246
#check roots247
#check roots248
#check roots249
#check pass24
#check roots250
#check roots251
#check roots252
#check roots253
#check roots254
#check roots255
#check roots256
#check roots257
#check roots258
#check roots259
#check pass25
#print axioms roots230
#print axioms roots231
#print axioms roots232
#print axioms roots233
#print axioms roots234
#print axioms roots235
#print axioms roots236
#print axioms roots237
#print axioms roots238
#print axioms roots239
#print axioms pass23
#print axioms roots240
#print axioms roots241
#print axioms roots242
#print axioms roots243
#print axioms roots244
#print axioms roots245
#print axioms roots246
#print axioms roots247
#print axioms roots248
#print axioms roots249
#print axioms pass24
#print axioms roots250
#print axioms roots251
#print axioms roots252
#print axioms roots253
#print axioms roots254
#print axioms roots255
#print axioms roots256
#print axioms roots257
#print axioms roots258
#print axioms roots259
#print axioms pass25

end Binary73.F2E5

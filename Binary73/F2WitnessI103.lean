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

theorem roots220 : ∀ s : Fin 7, test q220 (boxFor q220) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots221 : ∀ s : Fin 7, test q221 (boxFor q221) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots222 : ∀ s : Fin 7, test q222 (boxFor q222) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots223 : ∀ s : Fin 7, test q223 (boxFor q223) s
    ((![Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots224 : ∀ s : Fin 7, test q224 (boxFor q224) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots225 : ∀ s : Fin 7, test q225 (boxFor q225) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots226 : ∀ s : Fin 7, test q226 (boxFor q226) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots227 : ∀ s : Fin 7, test q227 (boxFor q227) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots228 : ∀ s : Fin 7, test q228 (boxFor q228) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots229 : ∀ s : Fin 7, test q229 (boxFor q229) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel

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

theorem roots230 : ∀ s : Fin 7, test q230 (boxFor q230) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots231 : ∀ s : Fin 7, test q231 (boxFor q231) s
    ((![Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1,Route.fromE 1,Route.joint 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots232 : ∀ s : Fin 7, test q232 (boxFor q232) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots233 : ∀ s : Fin 7, test q233 (boxFor q233) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots234 : ∀ s : Fin 7, test q234 (boxFor q234) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots235 : ∀ s : Fin 7, test q235 (boxFor q235) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots236 : ∀ s : Fin 7, test q236 (boxFor q236) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots237 : ∀ s : Fin 7, test q237 (boxFor q237) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots238 : ∀ s : Fin 7, test q238 (boxFor q238) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots239 : ∀ s : Fin 7, test q239 (boxFor q239) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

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
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots241 : ∀ s : Fin 7, test q241 (boxFor q241) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots242 : ∀ s : Fin 7, test q242 (boxFor q242) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots243 : ∀ s : Fin 7, test q243 (boxFor q243) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots244 : ∀ s : Fin 7, test q244 (boxFor q244) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots245 : ∀ s : Fin 7, test q245 (boxFor q245) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots246 : ∀ s : Fin 7, test q246 (boxFor q246) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots247 : ∀ s : Fin 7, test q247 (boxFor q247) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots248 : ∀ s : Fin 7, test q248 (boxFor q248) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots249 : ∀ s : Fin 7, test q249 (boxFor q249) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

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

end Binary73.F2E6

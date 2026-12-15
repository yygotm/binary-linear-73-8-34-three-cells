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

theorem roots250 : ∀ s : Fin 7, test q250 (boxFor q250) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots251 : ∀ s : Fin 7, test q251 (boxFor q251) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots252 : ∀ s : Fin 7, test q252 (boxFor q252) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots253 : ∀ s : Fin 7, test q253 (boxFor q253) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots254 : ∀ s : Fin 7, test q254 (boxFor q254) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots255 : ∀ s : Fin 7, test q255 (boxFor q255) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots256 : ∀ s : Fin 7, test q256 (boxFor q256) s
    ((![Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty257 : boxFor q257 4 = [] := by decide +kernel
theorem empty258 : boxFor q258 4 = [] := by decide +kernel
theorem roots259 : ∀ s : Fin 7, test q259 (boxFor q259) s
    ((![Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF,Route.fromE 0,Route.fromF] : Fin 7 → Route) s) = true := by decide +kernel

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
  · exact Or.inl empty257
  · exact Or.inl empty258
  · exact Or.inr (Or.inl (fun s => ⟨_,roots259 s⟩))

theorem roots260 : ∀ s : Fin 7, test q260 (boxFor q260) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem empty261 : boxFor q261 4 = [] := by decide +kernel
theorem empty262 : boxFor q262 4 = [] := by decide +kernel
theorem roots263 : ∀ s : Fin 7, test q263 (boxFor q263) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots264 : ∀ s : Fin 7, test q264 (boxFor q264) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots265 : ∀ s : Fin 7, test q265 (boxFor q265) s
    ((![Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1,Route.fromE 1] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots266 : ∀ s : Fin 7, test q266 (boxFor q266) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots267 : ∀ s : Fin 7, test q267 (boxFor q267) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots268 : ∀ s : Fin 7, test q268 (boxFor q268) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots269 : ∀ s : Fin 7, test q269 (boxFor q269) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass26 (q : Key) (hq : q ∈ block26) : Pass q := by
  simp only [block26,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots260 s⟩))
  · exact Or.inl empty261
  · exact Or.inl empty262
  · exact Or.inr (Or.inl (fun s => ⟨_,roots263 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots264 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots265 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots266 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots267 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots268 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots269 s⟩))

theorem roots270 : ∀ s : Fin 7, test q270 (boxFor q270) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots271 : ∀ s : Fin 7, test q271 (boxFor q271) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots272 : ∀ s : Fin 7, test q272 (boxFor q272) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots273 : ∀ s : Fin 7, test q273 (boxFor q273) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots274 : ∀ s : Fin 7, test q274 (boxFor q274) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots275 : ∀ s : Fin 7, test q275 (boxFor q275) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots276 : ∀ s : Fin 7, test q276 (boxFor q276) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots277 : ∀ s : Fin 7, test q277 (boxFor q277) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots278 : ∀ s : Fin 7, test q278 (boxFor q278) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots279 : ∀ s : Fin 7, test q279 (boxFor q279) s
    ((![Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8,Route.fromE 8] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass27 (q : Key) (hq : q ∈ block27) : Pass q := by
  simp only [block27,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots270 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots271 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots272 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots273 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots274 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots275 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots276 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots277 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots278 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots279 s⟩))


#check roots250
#check roots251
#check roots252
#check roots253
#check roots254
#check roots255
#check roots256
#check empty257
#check empty258
#check roots259
#check pass25
#check roots260
#check empty261
#check empty262
#check roots263
#check roots264
#check roots265
#check roots266
#check roots267
#check roots268
#check roots269
#check pass26
#check roots270
#check roots271
#check roots272
#check roots273
#check roots274
#check roots275
#check roots276
#check roots277
#check roots278
#check roots279
#check pass27
#print axioms roots250
#print axioms roots251
#print axioms roots252
#print axioms roots253
#print axioms roots254
#print axioms roots255
#print axioms roots256
#print axioms empty257
#print axioms empty258
#print axioms roots259
#print axioms pass25
#print axioms roots260
#print axioms empty261
#print axioms empty262
#print axioms roots263
#print axioms roots264
#print axioms roots265
#print axioms roots266
#print axioms roots267
#print axioms roots268
#print axioms roots269
#print axioms pass26
#print axioms roots270
#print axioms roots271
#print axioms roots272
#print axioms roots273
#print axioms roots274
#print axioms roots275
#print axioms roots276
#print axioms roots277
#print axioms roots278
#print axioms roots279
#print axioms pass27

end Binary73.F2E6

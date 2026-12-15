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

theorem roots530 : ∀ s : Fin 7, test q530 (boxFor q530) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots531 : ∀ s : Fin 7, test q531 (boxFor q531) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots532 : ∀ s : Fin 7, test q532 (boxFor q532) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots533 : ∀ s : Fin 7, test q533 (boxFor q533) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots534 : ∀ s : Fin 7, test q534 (boxFor q534) s
    ((![Route.fromE 9,Route.fromE 5,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots535 : ∀ s : Fin 7, test q535 (boxFor q535) s
    ((![Route.fromE 9,Route.fromE 5,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9,Route.fromE 9] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots536 : ∀ s : Fin 7, test q536 (boxFor q536) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots537 : ∀ s : Fin 7, test q537 (boxFor q537) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots538 : ∀ s : Fin 7, test q538 (boxFor q538) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots539 : ∀ s : Fin 7, test q539 (boxFor q539) s
    ((![Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5,Route.fromE 5] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass53 (q : Key) (hq : q ∈ block53) : Pass q := by
  simp only [block53,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots530 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots531 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots532 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots533 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots534 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots535 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots536 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots537 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots538 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots539 s⟩))

theorem roots540 : ∀ s : Fin 7, test q540 (boxFor q540) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots541 : ∀ s : Fin 7, test q541 (boxFor q541) s
    ((![Route.ue 5,Route.fromE 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5,Route.ue 5] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots542 : ∀ s : Fin 7, test q542 (boxFor q542) s
    ((![Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots543 : ∀ s : Fin 7, test q543 (boxFor q543) s
    ((![Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots544 : ∀ s : Fin 7, test q544 (boxFor q544) s
    ((![Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots545 : ∀ s : Fin 7, test q545 (boxFor q545) s
    ((![Route.ue 13,Route.fromE 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13,Route.ue 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots546 : ∀ s : Fin 7, test q546 (boxFor q546) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots547 : ∀ s : Fin 7, test q547 (boxFor q547) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots548 : ∀ s : Fin 7, test q548 (boxFor q548) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots549 : ∀ s : Fin 7, test q549 (boxFor q549) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass54 (q : Key) (hq : q ∈ block54) : Pass q := by
  simp only [block54,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots540 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots541 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots542 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots543 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots544 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots545 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots546 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots547 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots548 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots549 s⟩))

theorem roots550 : ∀ s : Fin 7, test q550 (boxFor q550) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots551 : ∀ s : Fin 7, test q551 (boxFor q551) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots552 : ∀ s : Fin 7, test q552 (boxFor q552) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots553 : ∀ s : Fin 7, test q553 (boxFor q553) s
    ((![Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13,Route.fromE 13] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots554 : ∀ s : Fin 7, test q554 (boxFor q554) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots555 : ∀ s : Fin 7, test q555 (boxFor q555) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots556 : ∀ s : Fin 7, test q556 (boxFor q556) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots557 : ∀ s : Fin 7, test q557 (boxFor q557) s
    ((![Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10,Route.fromE 10] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots558 : ∀ s : Fin 7, test q558 (boxFor q558) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel
theorem roots559 : ∀ s : Fin 7, test q559 (boxFor q559) s
    ((![Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2,Route.fromE 2] : Fin 7 → Route) s) = true := by decide +kernel

theorem pass55 (q : Key) (hq : q ∈ block55) : Pass q := by
  simp only [block55,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots550 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots551 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots552 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots553 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots554 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots555 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots556 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots557 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots558 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots559 s⟩))


#check roots530
#check roots531
#check roots532
#check roots533
#check roots534
#check roots535
#check roots536
#check roots537
#check roots538
#check roots539
#check pass53
#check roots540
#check roots541
#check roots542
#check roots543
#check roots544
#check roots545
#check roots546
#check roots547
#check roots548
#check roots549
#check pass54
#check roots550
#check roots551
#check roots552
#check roots553
#check roots554
#check roots555
#check roots556
#check roots557
#check roots558
#check roots559
#check pass55
#print axioms roots530
#print axioms roots531
#print axioms roots532
#print axioms roots533
#print axioms roots534
#print axioms roots535
#print axioms roots536
#print axioms roots537
#print axioms roots538
#print axioms roots539
#print axioms pass53
#print axioms roots540
#print axioms roots541
#print axioms roots542
#print axioms roots543
#print axioms roots544
#print axioms roots545
#print axioms roots546
#print axioms roots547
#print axioms roots548
#print axioms roots549
#print axioms pass54
#print axioms roots550
#print axioms roots551
#print axioms roots552
#print axioms roots553
#print axioms roots554
#print axioms roots555
#print axioms roots556
#print axioms roots557
#print axioms roots558
#print axioms roots559
#print axioms pass55

end Binary73.F2E5

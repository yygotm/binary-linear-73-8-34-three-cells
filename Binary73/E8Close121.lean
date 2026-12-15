import Binary73.OutsideRow51
import Binary73.Chart50
import Binary73.FZero49
import Binary73.F2Rows100
import Binary73.E8Walsh121
import BinaryBasics.Basic
import CodeArithmetic.Weight
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Chart51
import Binary73.F1Tables113
import Binary73.F2Check101
import Binary73.F2Frame101
import Binary73.E8Shared121
import Binary73.E8Rows121
import Binary73.E8Check121
import Binary73.E8Join121
import Binary73.E8Profile121
import Binary73.F3Refine93
import Binary73.F3Frame94
import Binary73.F4Frame89
import Binary73.E8Test121
import Binary73.E8Shelf121
import Binary73.E8Spike121
import Binary73.E8Row121
import Binary73.E8RootA0121
import Binary73.E8RootA1121
import Binary73.E8RootA2121
import Binary73.E8RootA3121
import Binary73.E8RootA4121
import Binary73.E8RootA5121
import Binary73.E8RootA6121
import Binary73.E8RootA7121
import Binary73.E8RootA8121
import Binary73.E8RootA9121
import Binary73.E8RootB0121
import Binary73.E8RootB1121
import Binary73.E8RootB2121
import Binary73.E8RootB3121
import Binary73.E8RootB4121
import Binary73.E8RootB5121
import Binary73.E8RootB6121
import Binary73.E8RootB7121
import Binary73.E8RootB8121
import Binary73.E8RootB9121
import Binary73.E8RootC0121
import Binary73.E8RootC1121
import Binary73.E8RootC2121
import Binary73.E8RootC3121
import Binary73.E8RootC4121
import Binary73.E8RootC5121
import Binary73.E8RootC6121
import Binary73.E8RootC7121
import Binary73.E8RootC8121
import Binary73.E8RootC9121
import Binary73.E8RootD0121
import Binary73.E8RootD1121
import Binary73.E8RootD2121
import Binary73.E8RootD3121
import Binary73.E8RootD4121
import Binary73.E8RootD5121
import Binary73.E8RootD6121
import Binary73.E8RootD7121
import Binary73.E8RootD8121
import Binary73.E8RootD9121
import Binary73.E8RootE0121
import Binary73.E8RootE1121
import Binary73.E8RootE2121
import Binary73.E8RootE3121
import Binary73.E8RootE4121
import Binary73.E8RootE5121
import Binary73.E8RootE6121
import Binary73.E8RootE7121
import Binary73.E8RootE8121

namespace Binary73.E8T0
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem checked : Checked := by
  refine assemble_bands ?_
  intro bs mem
  simp only [Binary73.F1E7.bands,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7

theorem all_roots (q : Binary73.F2E2.Key) (hq : q ∈ survivors q.1.1) : Binary73.E8T0.Pass q := by
  obtain ⟨kv,hkv,mem⟩ : ∃ kv : Fin 256 × List Binary73.F2E2.Key,
      kv ∈ shelves.filter (fun t => decide (t.1 = q.1.1)) ∧ q ∈ kv.2 :=
    List.mem_flatMap.mp hq
  have h : kv ∈ shelves := (List.mem_filter.mp hkv).1
  simp only [shelves,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0 q mem
  · exact pass1 q mem
  · exact pass2 q mem
  · exact pass3 q mem
  · exact pass4 q mem
  · exact pass5 q mem
  · exact pass6 q mem
  · exact pass7 q mem
  · exact pass8 q mem
  · exact pass9 q mem
  · exact pass10 q mem
  · exact pass11 q mem
  · exact pass12 q mem
  · exact pass13 q mem
  · exact pass14 q mem
  · exact pass15 q mem
  · exact pass16 q mem
  · exact pass17 q mem
  · exact pass18 q mem
  · exact pass19 q mem
  · exact pass20 q mem
  · exact pass21 q mem
  · exact pass22 q mem
  · exact pass23 q mem
  · exact pass24 q mem
  · exact pass25 q mem
  · exact pass26 q mem
  · exact pass27 q mem
  · exact pass28 q mem
  · exact pass29 q mem
  · exact pass30 q mem
  · exact pass31 q mem
  · exact pass32 q mem
  · exact pass33 q mem
  · exact pass34 q mem
  · exact pass35 q mem
  · exact pass36 q mem
  · exact pass37 q mem
  · exact pass38 q mem
  · exact pass39 q mem
  · exact pass40 q mem
  · exact pass41 q mem
  · exact pass42 q mem
  · exact pass43 q mem
  · exact pass44 q mem
  · exact pass45 q mem
  · exact pass46 q mem
  · exact pass47 q mem
  · exact pass48 q mem

theorem physical_profile {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {r : Binary73.F3Refine93.Picks}
    (data : Binary73.E8T0.Joint a b c x r) :
    Binary73.E8T0.profileOK (Binary73.F4T1.linesOf (Binary73.F3T4.rewrap x)) = true :=
  Binary73.E8T0.profile_of_frame (a := a) (b := b) (c := c) (x := x)
    (Binary73.E8T0.actual_holds data) (Binary73.E8T0.all_roots _ (Binary73.E8T0.listed data Binary73.E8T0.checked))

open scoped Classical
noncomputable section
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
    {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem four_profile {G : BinaryBasics.Word 4 ≃ᵃ[CodeArithmetic.F] BinaryBasics.Word 4}
    {b : BinaryBasics.Word 3 ≃ₗ[CodeArithmetic.F] Binary73.Leaf50.D U pos.Q}
    {σ : Binary73.Leaf50.D U pos.Q →ₗ[CodeArithmetic.F] BinaryBasics.Word 4}
    {ma mb mc : Fin 256} {r : Binary73.F3Refine93.Picks}
    (setup : Binary73.F2E2.Setup pos ch G b σ)
    (four : Binary73.E8T0.Four (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)))
    (joint : Binary73.E8T0.Joint ma mb mc (Binary73.F2E1.realRows (pos := pos) ch G b σ) r) :
    let lines := Binary73.F4T1.linesOf (Binary73.F3T4.rewrap (Binary73.F2E1.realRows (pos := pos) ch G b σ))
    40 ≤ Binary73.E8T0.innerMax lines ∧
      (77 + Binary73.E8T0.planeM lines < 2 * Binary73.E8T0.innerMax lines ∨
      (Binary73.E8T0.innerMax lines = 40 ∧ Binary73.E8T0.planeM lines = 3)) := by
  let lines := Binary73.F4T1.linesOf (Binary73.F3T4.rewrap (Binary73.F2E1.realRows (pos := pos) ch G b σ))
  have ok := Binary73.E8T0.physical_profile joint
  have le : Binary73.E8T0.peakDiff lines ≤ 3 := Binary73.E8T0.four_peak_bound setup four
  change decide (Binary73.E8T0.peakDiff lines = 6 ∨ Binary73.E8T0.peakDiff lines = 3 ∧
    40 ≤ Binary73.E8T0.innerMax lines ∧
      (77 + Binary73.E8T0.planeM lines < 2 * Binary73.E8T0.innerMax lines ∨
      (Binary73.E8T0.innerMax lines = 40 ∧ Binary73.E8T0.planeM lines = 3))) = true at ok
  rcases of_decide_eq_true ok with six | ⟨_,rest⟩
  · omega
  · exact rest

theorem excludes_leaf080 (heavy : Binary73.Heavy71) (cell : Binary73.Intrinsic.Cell C U 34)
    (pos : Binary73.Trunk51.Position C U) : ¬ Binary73.Trunk51.AtLeaf pos 0 8 0 := by
  intro leaf
  obtain ⟨ch0,fam0,noF,eight,noT⟩ := leaf
  have p0 := (Binary73.Trunk51.cell_iff.mp cell).1
  rcases Binary73.E8T0.e_spectrum p0 fam0 eight with peak|four
  · exact Binary73.E8T0.spike_impossible heavy cell fam0 eight peak
  obtain ⟨G,idx,b,σ,picks,st,_,_,bf,be,sk,data⟩ :=
    Binary73.E8T0.cover_at heavy cell pos ch0 fam0 eight
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  have frameData : Binary73.F2E2.Setup pos ch0 G b σ := ⟨st,bf,be,sk⟩
  exact Binary73.E8T0.reject_frame heavy p (Binary73.F2E2.makeFrame p frameData)
    (Binary73.F2E2.actual_exterior p frameData)
    (Binary73.E8T0.actual_holds data)
    (Binary73.E8T0.all_roots _ (Binary73.E8T0.listed data Binary73.E8T0.checked))

end

#check Binary73.E8T0.checked
#check Binary73.E8T0.all_roots
#check Binary73.E8T0.physical_profile
#check Binary73.E8T0.four_profile
#check Binary73.E8T0.excludes_leaf080

#print axioms Binary73.E8T0.checked
#print axioms Binary73.E8T0.all_roots
#print axioms Binary73.E8T0.physical_profile
#print axioms Binary73.E8T0.four_profile
#print axioms Binary73.E8T0.excludes_leaf080

end Binary73.E8T0

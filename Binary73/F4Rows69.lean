import Binary73.F4Bridge68

namespace Binary73.F4Rows69
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false


def vertices : List Label := [0,1,2,4,8]

def patterns : List (List ℕ) :=
  [[4,1,1,1,1], [3,3,1,1], [4,2,1,1], [5,2,1], [4,3,1]]

def sumLabel (w : List ℕ) : Label :=
  (vertices.zip w).foldl (fun s p => if p.2 % 2 = 1 then s ^^^ p.1 else s) (0 : Label)

def profiles : List (List ℕ × Label) := patterns.map fun w => (w, sumLabel w)

/-- idxOf returns 5 off the five vertices. Taking at most five entries also
    makes lookup agree with zip when the weight list ends before vertex 8. -/
def slot (x : Label) : ℕ := vertices.idxOf x

def raw (w : List ℕ) (x : Label) : ℕ := ((w.take 5)[slot x]?).getD 0

def candidate (w : List ℕ) (v h o : Label) : List ℕ :=
  (lifted v h o).map (raw w)

def rowsFor (p : List ℕ × Label) : List (List ℕ) :=
  (directions p.2).flatMap fun h =>
    (origins p.2 h).map fun o => candidate p.1 p.2 h o

def f_rows : List (List ℕ) := profiles.flatMap rowsFor

theorem profiles_eq : profiles =
    [([4,1,1,1,1],15), ([3,3,1,1],7), ([4,2,1,1],6), ([5,2,1],2), ([4,3,1],3)] := by
  decide +kernel

/-- This is an output length, with all repeated rows retained. -/
theorem f_rows_length : f_rows.length = 140 := by decide +kernel

theorem candidate_mem {w : List ℕ} {v h o : Label} (pair : (w,v) ∈ profiles)
    (hh : h ∈ directions v) (ho : o ∈ origins v h) :
    candidate w v h o ∈ f_rows := by
  unfold f_rows
  apply List.mem_flatMap.mpr
  refine ⟨(w,v),pair,?_⟩
  unfold rowsFor
  exact List.mem_flatMap.mpr ⟨h,hh,List.mem_map.mpr ⟨o,ho,rfl⟩⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}

private theorem slot_vertex (x : Label) (i : Fin 5) :
    slot x = i.val ↔ smallWord x = vertex i.val := by
  rw [vertex_labels i]
  have inj : Function.Injective smallWord := Example50.enumSmall.injective
  rw [inj.eq_iff]
  exact (by decide +kernel : ∀ y : Label, ∀ j : Fin 5,
    slot y = j.val ↔ y = (![0,1,2,4,8] : Fin 5 → Label) j) x i

/-- Includes unused simplex vertices as well as labels outside the simplex. -/
theorem outside_zero (P : Placement pts) (x : Label) (out : ¬ slot x < P.n + 1) :
    freq (place P.L P.b ∘ pts) (smallWord x) = 0 := by
  have absent : smallWord x ∉ suppPts (place P.L P.b ∘ pts) := by
    rw [P.image_eq]
    intro mem
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
    have hi5 : i.val < 5 := Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ P.bound)
    have e : slot x = i.val := (slot_vertex x ⟨i.val, hi5⟩).mpr hi.symm
    apply out
    rw [e]
    exact i.isLt
  rw [freq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht eq
  exact absent (Finset.mem_image.mpr ⟨t,ht,eq⟩)

theorem raw_frequency (P : Placement pts) (x : Label) :
    raw (profileList P) x = freq (place P.L P.b ∘ pts) (smallWord x) := by
  have bound := P.bound
  have len : (profileList P).length ≤ 5 := by
    rw [profileList, List.length_ofFn]
    omega
  rw [raw, List.take_of_length_le len, profileList, List.getElem?_ofFn]
  by_cases hx : slot x < P.n + 1
  · rw [dif_pos hx]
    have e : smallWord x = vertex (slot x) :=
      (slot_vertex x ⟨slot x, by omega⟩).mp rfl
    change freq (place P.L P.b ∘ pts) (vertex (slot x)) = _
    rw [e]
  · rw [dif_neg hx]
    exact (outside_zero P x hx).symm

private theorem weight_mem {w : List ℕ} (hw : OrderedFive w) : w ∈ patterns := by
  unfold OrderedFive at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem sum_matches {w : List ℕ} {z : Word 4} (hz : SumLabels w z) :
    smallWord (sumLabel w) = z := by
  unfold SumLabels at hz
  rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    decide +kernel

/-- The direction v is tied to the actual ordered weights, not chosen independently. -/
theorem profile_mem (P : Placement pts) (sums : EightSums ch pts P)
    (hvL : smallWord v = P.L (smallWord 1)) :
    (profileList P,v) ∈ profiles := by
  have hw : OrderedFive (profileList P) := P.pattern
  have inj : Function.Injective smallWord := Example50.enumSmall.injective
  have e : sumLabel (profileList P) = v :=
    inj ((sum_matches sums.labels).trans hvL.symm)
  unfold profiles
  exact List.mem_map.mpr ⟨profileList P,weight_mem hw,Prod.ext rfl e⟩

/-- Physical multiplicity in the new order, read through the given inverse placement. -/
def physicalAt (pos : Position C U) (ch : Chart C U) (P : Placement pts)
    (M : Word 4 ≃ₗ[F] Word 4) (o i : Label) : ℕ :=
  mult ch pos.f.val (Example50.enumSmall.symm (back P M o (smallWord i)))

theorem row_eq (P : Placement pts) (br : Bridge pos ch P v h o M) :
    candidate (profileList P) v h o = List.ofFn (physicalAt pos ch P M o) := by
  let q := freq (place P.L P.b ∘ pts)
  calc
    _ = (lifted v h o).map (q ∘ smallWord) := by
      unfold candidate
      exact List.map_congr_left fun x _ => raw_frequency P x
    _ = ((lifted v h o).map smallWord).map q := List.map_map.symm
    _ = ((List.finRange 16).map (fun i => sigma M o (smallWord i))).map q := by
      rw [br.ordered]
    _ = List.ofFn (physicalAt pos ch P M o) := by
      rw [List.map_map, List.ofFn_eq_map]
      apply List.map_congr_left
      intro i _
      exact br.counts (smallWord i)

theorem component_eq (P : Placement pts) (br : Bridge pos ch P v h o M) (i : Label) :
    (candidate (profileList P) v h o)[i.val]? =
      some (mult ch pos.f.val (Example50.enumSmall.symm (back P M o (smallWord i)))) := by
  rw [row_eq P br, List.getElem?_ofFn, dif_pos i.isLt] <;> rfl

/-- Both list membership statements use this one chart, origin and linear map. -/
structure Matches (pos : Position C U) (ch : Chart C U) (P : Placement pts)
    (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4) : Prop where
  pair : (profileList P,v) ∈ profiles
  generated : candidate (profileList P) v h o ∈ f_rows
  orderedEq : candidate (profileList P) v h o = List.ofFn (physicalAt pos ch P M o)
  component : ∀ i : Label, (candidate (profileList P) v h o)[i.val]? =
    some (mult ch pos.f.val (Example50.enumSmall.symm (back P M o (smallWord i))))
  physical_mem : List.ofFn (physicalAt pos ch P M o) ∈ f_rows

theorem rows_at (P : Placement pts) (sums : EightSums ch pts P)
    (hvL : smallWord v = P.L (smallWord 1)) (hh : h ∈ directions v)
    (ho : o ∈ origins v h) (br : Bridge pos ch P v h o M) :
    Matches pos ch P v h o M := by
  have hp := profile_mem P sums hvL
  have generated := candidate_mem hp hh ho
  have eq := row_eq P br
  refine ⟨hp,generated,eq,component_eq P br,?_⟩
  rw [← eq]
  exact generated

/-- Append the row conclusion inside the existential block of Bridged. -/
def Listed (pos : Position C U) (ch : Chart C U) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M

theorem rows_of_bridged (P : Placement pts) (sums : EightSums ch pts P)
    (bridged : Bridged pos ch P) : Listed pos ch P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br⟩ :=
    bridged
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,
    rows_at P sums hvL hh ho br⟩

theorem rows_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ Listed pos ch P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,bridged⟩ :=
    bridge_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    rows_of_bridged P sums bridged⟩

#check profiles_eq
#check f_rows_length
#check candidate_mem
#check outside_zero
#check raw_frequency
#check profile_mem
#check row_eq
#check component_eq
#check rows_at
#check rows_of_bridged
#check rows_of_leaf
#print axioms profiles_eq
#print axioms f_rows_length
#print axioms candidate_mem
#print axioms outside_zero
#print axioms raw_frequency
#print axioms profile_mem
#print axioms row_eq
#print axioms component_eq
#print axioms rows_at
#print axioms rows_of_bridged
#print axioms rows_of_leaf

/-- Optional f_phases checks on the generated lists alone. Use the existing
    Walsh convention and odd labels 1+2t, with zero-based lookup. -/
def oddCoeff (r : List ℕ) (t : Fin 8) : ℤ :=
  Trunk51.hat (fun i => Int.ofNat ((r[i.val]?).getD 0)) (oddLabel t)

abbrev PhaseBounds (r : List ℕ) : Prop :=
  r.length = 16 ∧
  (∀ t : Fin 8, (oddCoeff r t).natAbs = 2 ∨ (oddCoeff r t).natAbs = 6) ∧
  ((List.finRange 8).filter fun t => decide ((oddCoeff r t).natAbs = 6)).length = 4

private theorem checked_profile (p : List ℕ × Label) (hp : p ∈ profiles) :
    (rowsFor p).all (fun r => decide (PhaseBounds r)) = true := by
  rw [profiles_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem f_phases_bounds (r : List ℕ) (hr : r ∈ f_rows) : PhaseBounds r := by
  unfold f_rows at hr
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hr
  exact of_decide_eq_true (List.all_eq_true.mp (checked_profile p hp) r mem)

#check f_phases_bounds
#print axioms f_phases_bounds

end
end Binary73.F4Rows69

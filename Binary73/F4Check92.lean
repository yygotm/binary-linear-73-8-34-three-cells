import Binary73.F4Cross92

namespace Binary73.F4T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81 F4ERefine82 F4Outer83
open Coincident52 (rad nZero qrad card_rad rad_weight_sum dir dir_inj dir_xor)
open Leaf62056 (k pairPi pairTerm tau tauTerm pi_identity)
open scoped BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F4Blocks84 F4Gate86 F4Scale86 F4Cache87 F4Reps87

open F4T1 (Ix plus low Frame weightAt Box Holds least least_le lowW lowW_le
  shape translate_sum joint_cut demand demand_le bonus radCost cost_le
  narrowBox not_violates violates peak
  Trace trace_of_extracted makeFrame boxFor leader_values guarded_all_at)
open F4T2 (cut mixed_pair spread spread_ge floorSum floor_le highW)


/-- Both inputs are shifted f words in exactly the given box. -/
def ff (box : Box) (kf : List ℕ) (a b : Label) : Bool :=
  violates box (1,a) (1,b) (weightAt 1 kf a) (weightAt 1 kf b)

/-- The second input is an e shift in the same box. -/
def fe (box : Box) (kf ke : List ℕ) (a b : Label) : Bool :=
  crossFail box (1,a) (2,b) (weightAt 1 kf a) (weightAt 2 ke b)

/-- Only the actual maximum of the f row can select a branch.
    Any other maximum makes the finite test fail on a nonempty box. -/
def zeroBox (r : Fin 140) (kf ke : List ℕ) (box : Box) : Bool :=
  (List.finRange 8).any (fun u => (box u).isEmpty) ||
    ((decide (peak kf = 48) && ff box kf 0 4) ||
     (decide (peak kf = 46) &&
       (if r = 30 then fe box kf ke 8 12 else
        if r = 31 then fe box kf ke 12 8 else ff box kf 8 12)))

section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : Rows} {box : Box}

theorem no_ff (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (hb : Holds box rs) (a b : Label) :
    ff box (rs 0).values a b ≠ true := by
  have h := not_violates heavy p W hb (1,a) (1,b) rfl (show (1 : Fin 8) ≠ 0 by decide)
  rw [W.readW 1 a,W.readW 1 b] at h
  exact h

theorem no_fe (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (hb : Holds box rs) (a b : Label) :
    fe box (rs 0).values (rs 1).values a b ≠ true := by
  have h := no_cross heavy p W hb (1,a) (2,b)
    (show (1 : Fin 8) ≠ 0 by decide) (show (2 : Fin 8) ≠ 0 by decide)
  rw [W.readW 1 a,W.readW 2 b] at h
  exact h

theorem alternatives (r : Fin 140) (hb : Holds box rs)
    (ok : zeroBox r (rs 0).values (rs 1).values box = true) :
    (peak (rs 0).values = 48 ∧ ff box (rs 0).values 0 4 = true) ∨
    (peak (rs 0).values = 46 ∧
      (fe box (rs 0).values (rs 1).values 8 12 = true ∨
       fe box (rs 0).values (rs 1).values 12 8 = true ∨
       ff box (rs 0).values 8 12 = true)) := by
  unfold zeroBox at ok
  rcases Bool.or_eq_true_iff.mp ok with dead | pass
  · obtain ⟨u,_,hu⟩ := List.any_eq_true.mp dead
    have mem := hb u
    cases e : box u with
    | nil => simp [e] at mem
    | cons => simp [e] at hu
  rcases Bool.or_eq_true_iff.mp pass with big | small
  · obtain ⟨m,h⟩ := Bool.and_eq_true_iff.mp big
    exact .inl ⟨of_decide_eq_true m,h⟩
  obtain ⟨m,h⟩ := Bool.and_eq_true_iff.mp small
  refine .inr ⟨of_decide_eq_true m,?_⟩
  split at h
  · exact .inl h
  split at h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem reject_zero (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (hb : Holds box rs) (r : Fin 140)
    (ok : zeroBox r (rs 0).values (rs 1).values box = true) : False := by
  rcases alternatives r hb ok with ⟨_,h⟩ | ⟨_,h|h|h⟩
  · exact no_ff heavy p W hb 0 4 h
  · exact no_fe heavy p W hb 8 12 h
  · exact no_fe heavy p W hb 12 8 h
  · exact no_ff heavy p W hb 8 12 h
end

def tryZero (r : Fin 140) (kf : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong : Fin 256) (ds ns : Fin 7 → ℕ) (s : Fin 8 → ℤ) : Bool :=
  match tryTau b strong s 0 with
  | none => true
  | some ke => zeroBox r kf ke (narrowBox kf ke ds ns mask)

def checkPair (r : Fin 140) (kf : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong : Fin 256) (ds ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => tryZero r kf mask b strong ds ns s

def checkKey (r : Fin 140) (kf : List ℕ) (nf : Fin 7 → ℕ) (a b d strong : Fin 256) : Bool :=
  let mask := maskAt a b d
  let ds := domainBits nf mask
  emptySlot ds || (eVectors ds).all (checkPair r kf mask b strong ds)

def checkGate (r : Fin 140) (kf : List ℕ) (b d : Fin 256) : Gate → Bool
  | .noCounts | .oddA => false
  | .ready counts a strong =>
    match decodeSeven counts with
    | none => false
    | some nf => checkKey r kf nf a b d strong

def checkAt (r : Fin 140) (b d : Fin 32) : Bool :=
  checkGate r (rowK r) (atMask b) (atMask d) (table r)

def AllZero : Prop := ∀ r ∈ reps, ∀ b d, checkAt r b d = true




#check no_ff
#check no_fe
#check alternatives
#check reject_zero
#print axioms no_ff
#print axioms no_fe
#print axioms alternatives
#print axioms reject_zero

end Binary73.F4T0

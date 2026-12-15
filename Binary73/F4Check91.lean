import Binary73.F4Cut91

namespace Binary73.F4T2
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
  boxOK issue reject_issued narrowBox readPartner not_violates
  Trace trace_of_extracted makeFrame boxFor leader_values list_pick89 guarded_all_at)

/-- These are proposed partners only. The test checks both row tags
    and the strict inequality for the actual radical under consideration. -/
def mates (r : Fin 140) (s : Fin 7) : List Ix :=
  if r = 58 then
    if s = 3 then [(2,9),(2,11)] else if s = 4 then [(2,10),(2,8)] else [(1,10)]
  else
    if s = 3 then [(2,15),(2,13)] else if s = 4 then [(2,12),(2,14)] else [(1,14)]

def atRoot (r : Fin 140) (kf ke : List ℕ) (box : Box) (a : Label) (s : Fin 7) : Bool :=
  mixedFail box (1,a) (weightAt 1 kf a) s ||
    (mates r s).any fun y =>
      decide (y.1 = 1 ∨ y.1 = 2) &&
      jointFail box (1,a) y (weightAt 1 kf a) (readPartner kf ke y) s

def testBox (r : Fin 140) (kf ke : List ℕ) (box : Box) : Bool :=
  if r = 58 ∨ r = 59 then
    (List.finRange 8).any (fun u => (box u).isEmpty) ||
    (List.finRange 7).all (atRoot r kf ke box (if r = 58 then 8 else 12))
  else boxOK r kf ke box

theorem reject_test {C : BinaryCode 73} {U : Submodule F C} {pos : Position C U}
    {ch : Chart C U} {rs : Rows} {box : Box} (heavy : Heavy71) (p : Parent C U)
    (W : Frame pos ch rs) (hb : Holds box rs) (r : Fin 140)
    (cert : testBox r (rs 0).values (rs 1).values box = true) : False := by
  unfold testBox at cert
  split at cert
  · rcases Bool.or_eq_true_iff.mp cert with dead | passed
    · obtain ⟨u,_,hu⟩ := List.any_eq_true.mp dead
      have mem := hb u
      cases e : box u with
      | nil => simp [e] at mem
      | cons => simp [e] at hu
    obtain ⟨s,hs⟩ := F4T1.one_shape p W
    let a : Label := if r = 58 then 8 else 12
    have h : atRoot r (rs 0).values (rs 1).values box a s = true :=
      List.all_eq_true.mp passed s (List.mem_finRange s)
    have wx : (wt (W.word (1,a)).val:ℤ) = weightAt 1 (rs 0).values a := W.readW 1 a
    unfold atRoot at h
    rcases Bool.or_eq_true_iff.mp h with mix | joint
    · have no := no_mixed heavy p W hb s hs (1,a) (show (1 : Fin 8) ≠ 0 by decide)
      rw [wx] at no
      exact no mix
    obtain ⟨y,_,hy⟩ := List.any_eq_true.mp joint
    obtain ⟨tag,bad⟩ := Bool.and_eq_true_iff.mp hy
    have kind : y.1 = 1 ∨ y.1 = 2 := of_decide_eq_true tag
    have wy : (wt (W.word y).val:ℤ) = readPartner (rs 0).values (rs 1).values y := by
      rcases y with ⟨u,b⟩
      change u = 1 ∨ u = 2 at kind
      rcases kind with rfl | rfl
      · exact W.readW 1 b
      · exact W.readW 2 b
    have no := no_joint heavy p W hb s hs (1,a) y rfl (by omega)
    rw [wx,wy] at no
    exact no bad
  · exact reject_issued heavy p W hb (issue (r := r) (kf := (rs 0).values)
      (ke := (rs 1).values) hb cert)

def doubleT : List (Fin 256) := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192]

theorem double_cover : ∀ m : Fin 256, countBits 8 m.val = 2 ↔ m ∈ doubleT := by
  decide +kernel

def checkPair (r : Fin 140) (kf : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong : Fin 256) (ds ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => doubleT.all fun t =>
    match tryTau b strong s t with
    | none => true
    | some ke => testBox r kf ke (narrowBox kf ke ds ns mask)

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

def AllDouble : Prop := ∀ r ∈ reps, ∀ b d, checkAt r b d = true



#check reject_test
#check double_cover
#print axioms reject_test
#print axioms double_cover

end Binary73.F4T2

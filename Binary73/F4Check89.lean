import Binary73.F4Bounds89

namespace Binary73.F4T1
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

/-- Intersect the witnesses at a single type in the order f, ordinary
    projections, e, then the count of the proposed ordinary row. -/
def accepts (ds ns : Fin 7 → ℕ) (t : Fin 7) (w : RowData) : Bool :=
  (List.finRange 7).all fun i =>
    decide ((ds i &&& bucket i 1 (ns i) &&& bucket i t (w.counts i)) ≠ 0)

def narrowBox (kf ke : List ℕ) (ds ns : Fin 7 → ℕ) (mask : Fin 7 → Fin 256) : Box :=
  Fin.cases [uLine] fun t =>
    if t = 0 then [kf] else if t = 1 then [ke] else
      ((ordinaryPool (mask t)).filter (accepts ds ns t)).map RowData.values

theorem narrow_holds {rs : Rows} {mask : Fin 7 → Fin 256} {r : Picks}
    (agree : ∀ t, Agrees r t (rs t))
    (pool : ∀ t ∈ ordinaryZ, rs t ∈ poolsFor mask t) :
    Holds (narrowBox (rs 0).values (rs 1).values (domainBits (rs 0).counts mask)
      (rs 1).counts mask) rs := by
  have rows (t : Fin 7) (ht : t ∈ ordinaryZ) : rs t ∈ ordinaryPool (mask t) := by
    have q := pool t ht
    rw [pool_at mask t ht] at q
    exact q
  have hit (i t : Fin 7) : (bucket i t ((rs t).counts i)).testBit (r i).val = true :=
    bucket_hit i t _ (r i) ((mem_matchRegion (smallSize i) t ((rs t).counts i) (r i)).mp (agree t i))
  have dirB (i t : Fin 7) (ht : t ∈ ordinaryZ) :
      (dirBits i t (mask t)).testBit (r i).val = true :=
    dir_hit i t _ (r i) (rows t ht) ((mem_matchRegion (smallSize i) t ((rs t).counts i) (r i)).mp (agree t i))
  have dsB (i : Fin 7) : (domainBits (rs 0).counts mask i).testBit (r i).val = true := by
    simp [domainBits,Nat.testBit_and,hit i 0,dirB i 2 (by decide),dirB i 3 (by decide),
      dirB i 4 (by decide),dirB i 5 (by decide),dirB i 6 (by decide)]
  intro u
  cases u using Fin.cases with
  | zero => exact List.mem_singleton.mpr rfl
  | succ t =>
    change (rs t).values ∈ (if t = 0 then [(rs 0).values] else if t = 1 then
        [(rs 1).values] else ((ordinaryPool (mask t)).filter
        (accepts (domainBits (rs 0).counts mask) (rs 1).counts t)).map RowData.values)
    by_cases a : t = 0
    · subst t; rw [if_pos rfl]; exact List.mem_singleton.mpr rfl
    rw [if_neg a]
    by_cases b : t = 1
    · subst t; rw [if_pos rfl]; exact List.mem_singleton.mpr rfl
    rw [if_neg b]
    have ht := (by decide : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → j ∈ ordinaryZ) t a b
    refine List.mem_map.mpr ⟨rs t,List.mem_filter.mpr ⟨rows t ht,?_⟩,rfl⟩
    unfold accepts
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    intro hz
    have test := congrArg (fun n : ℕ => n.testBit (r i).val) hz
    simp [Nat.testBit_and,dsB i,hit i 1,hit i t] at test

/-- The first word must attain the actual peak. At 52 the sole
    certificate is the repeated word. At 50 try only a few partners.
    Omitting a partner can only make the verification fail. -/
def partners (r : Fin 140) (a : Label) (m : ℤ) : List Ix :=
  if m = 52 then [(1,a)] else
  if r = 58 then [(2,11)] else if r = 59 then [(2,15)] else
  if r = 62 ∨ r = 66 then [(1,12)] else
  if r = 63 ∨ r = 67 ∨ r = 71 then [(1,8)] else [(1,0),(1,1)]

def readPartner (kf ke : List ℕ) (y : Ix) : ℤ :=
  if y.1 = 1 then weightAt 1 kf y.2 else weightAt 2 ke y.2

def issued (kf ke : List ℕ) (box : Box) : Prop :=
  ∃ (a : Label) (y : Ix), weightAt 1 kf a = peak kf ∧
    (peak kf = 50 ∨ (peak kf = 52 ∧ y = (1,a))) ∧
    (y.1 = 1 ∨ y.1 = 2) ∧ violates box (1,a) y (peak kf) (readPartner kf ke y) = true

def boxOK (r : Fin 140) (kf ke : List ℕ) (box : Box) : Bool :=
  (List.finRange 8).any (fun u => (box u).isEmpty) ||
    ([0,4,8,12] : List Label).any fun a =>
      decide (weightAt 1 kf a = peak kf) &&
      (partners r a (peak kf)).any fun y =>
        decide ((peak kf = 50 ∨ (peak kf = 52 ∧ y = (1,a))) ∧ (y.1 = 1 ∨ y.1 = 2)) &&
        violates box (1,a) y (peak kf) (readPartner kf ke y)

theorem issue {r : Fin 140} {kf ke : List ℕ} {box : Box} {rs : Rows}
    (hb : Holds box rs) (ok : boxOK r kf ke box = true) : issued kf ke box := by
  unfold boxOK at ok
  rcases Bool.or_eq_true_iff.mp ok with dead | pass
  · obtain ⟨u,_,hu⟩ := List.any_eq_true.mp dead
    have mem := hb u
    cases e : box u with
    | nil => simp [e] at mem
    | cons => simp [e] at hu
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp pass
  obtain ⟨pa,rest⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨y,_,hy⟩ := List.any_eq_true.mp rest
  obtain ⟨b,q⟩ := Bool.and_eq_true_iff.mp hy
  exact ⟨a,y,of_decide_eq_true pa,(of_decide_eq_true b).1,(of_decide_eq_true b).2,q⟩

theorem reject_issued {C : BinaryCode 73} {U : Submodule F C} {pos : Position C U}
    {ch : Chart C U} {rs : Rows} {box : Box} (heavy : Heavy71) (p : Parent C U)
    (W : Frame pos ch rs) (hb : Holds box rs)
    (cert : issued (rs 0).values (rs 1).values box) : False := by
  obtain ⟨a,y,ha,_,hy,h⟩ := cert
  have wx : (wt (W.word (1,a)).val : ℤ) = peak (rs 0).values :=
    (W.readW 1 a).trans ha
  have wy : (wt (W.word y).val : ℤ) = readPartner (rs 0).values (rs 1).values y := by
    rcases y with ⟨u,b⟩
    change u = 1 ∨ u = 2 at hy
    rcases hy with rfl | rfl
    · exact W.readW 1 b
    · exact W.readW 2 b
  have bad := not_violates heavy p W hb (1,a) y rfl (by omega)
  rw [wx,wy] at bad
  exact bad h

def singleT : List (Fin 256) := [1,2,4,8,16,32,64,128]

theorem single_cover : ∀ m : Fin 256, countBits 8 m.val = 1 → m ∈ singleT := by
  decide +kernel

def checkPair (r : Fin 140) (kf : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong : Fin 256) (ds ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => singleT.all fun t =>
    match tryTau b strong s t with
    | none => true
    | some ke => boxOK r kf ke (narrowBox kf ke ds ns mask)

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

def AllChecked : Prop := ∀ r ∈ reps, ∀ b d, checkAt r b d = true


#check narrow_holds
#check issue
#check reject_issued
#check single_cover
#print axioms narrow_holds
#print axioms issue
#print axioms reject_issued
#print axioms single_cover

end Binary73.F4T1

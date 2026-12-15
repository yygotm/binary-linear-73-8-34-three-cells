import Binary73.F4Rad89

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

abbrev Box := Fin 8 → List (List ℕ)
def Holds (box : Box) (rs : Rows) : Prop := ∀ u, linesOf rs u ∈ box u

/-- A cap on a *lower* estimate only. No conclusion uses an empty list. -/
def least (xs : List ℤ) : ℤ := xs.foldr min 200

theorem least_le {xs : List ℤ} {a : ℤ} (h : a ∈ xs) : least xs ≤ a := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    change min b (least bs) ≤ a
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih h)

def lowW (box : Box) (x : Ix) : ℤ :=
  least ((box x.1).map fun row => weightAt x.1 row x.2)

def corr (a : Label) (xs ys : List ℕ) : ℤ :=
  (List.ofFn fun i : Label => (lineAt xs i : ℤ) * (lineAt ys (i ^^^ a) : ℤ)).sum

def lowRow (box : Box) (x : Ix) (u : Fin 8) : ℤ :=
  least ((box u).flatMap fun xs => (box (u ^^^ x.1)).map (corr x.2 xs))

/-- Both orientations, including U. No division is performed. -/
def twiceLocal (box : Box) (x : Ix) : ℤ :=
  (List.ofFn (lowRow box x)).sum

def baseConst (w : ℤ) : ℤ := if w % 4 = 0 then 640 else 676
def demand (box : Box) (x : Ix) (w : ℤ) : ℤ :=
  4*twiceLocal box x + 14*w - baseConst w

def radCost (box : Box) (x y : Ix) (s : Fin 7) : ℤ :=
  ∑ r ∈ shape s, (lowW box r + lowW box (plus (plus x y) r))

def bonus (x : Ix) (s : Fin 7) : ℤ := if x ∈ shape s then 64 else 0

/-- Both demands are formed once, independently of the plane index.
    A true result contradicts every possible ambient radical. -/
def violates (box : Box) (x y : Ix) (wx wy : ℤ) : Bool :=
  let lhs := demand box x wx + demand box y wy + (if y.1 = 1 then 128 else 0)
  (List.finRange 7).all fun s =>
    decide (1168 + bonus x s + bonus y s < lhs + 4*radCost box x y s)

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U}
variable {pos : Position C U} {rs : Rows} {box : Box}

theorem lowW_le (W : Frame pos ch rs) (hb : Holds box rs) (x : Ix) :
    lowW box x ≤ (wt (W.word x).val : ℤ) := by
  rcases x with ⟨u,a⟩
  rw [W.readW]
  exact least_le (List.mem_map.mpr ⟨_,hb u,rfl⟩)

theorem twiceLocal_le (W : Frame pos ch rs) (hb : Holds box rs)
    (x : Ix) (xn : W.word x ≠ 0) :
    twiceLocal box x ≤ 2*pairPi (W.word x) := by
  let term := pairTerm (W.word x)
  have each (u : Fin 8) : lowRow box x u ≤ ∑ a : Label, term (W.word (u,a)) := by
    have h : lowRow box x u ≤ corr x.2 (linesOf rs u) (linesOf rs (u ^^^ x.1)) :=
      least_le (List.mem_flatMap.mpr ⟨_,hb u,List.mem_map.mpr ⟨_,hb (u ^^^ x.1),rfl⟩⟩)
    refine le_trans h (le_of_eq ?_)
    rw [corr,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [term,pairTerm]
    rw [← W.add]
    simp only [plus,W.readK]
  have restricted : (∑ i : Ix, term (W.word i)) ≤ ∑ w : C, term w := by
    have sub : Finset.univ.image W.word ⊆ (Finset.univ : Finset C) :=
      Finset.subset_univ _
    have q := Finset.sum_le_sum_of_subset_of_nonneg (f := term) sub
      (fun w _ _ => Leaf62056.term_nonneg _ w)
    rw [Finset.sum_image W.inj.injOn] at q
    exact q
  rw [Leaf62056.twice_pi _ xn,twiceLocal,List.sum_ofFn]
  rw [Fintype.sum_prod_type] at restricted
  exact (Finset.sum_le_sum (fun u _ => each u)).trans restricted

theorem demand_le (heavy : Heavy71) (p : Parent C U) (W : Frame pos ch rs)
    (hb : Holds box rs) (s : Fin 7) (hs : (shape s).image W.word = rad C)
    (x : Ix) (xn : x.1 ≠ 0) :
    demand box x (wt (W.word x).val) ≤ 8*tau (W.word x) + bonus x s := by
  have nz : W.word x ≠ 0 := fun h => xn (congrArg Prod.fst (W.inj (h.trans W.zero.symm)))
  have lo := twiceLocal_le W hb x nz
  have eq := pi_identity heavy p (full_parent p pos.e pos.eight) (W.word x) nz
  have mem : W.word x ∈ rad C ↔ x ∈ shape s := by
    rw [← hs]; simp [Finset.mem_image,W.inj.eq_iff]
  have q : qbit (W.word x).val = 0 ↔ (wt (W.word x).val : ℤ) % 4 = 0 := by
    rw [qzero p]; omega
  unfold demand baseConst bonus
  by_cases hr : W.word x ∈ rad C
  · rw [if_pos hr] at eq
    rw [if_pos (mem.mp hr),if_pos (q.mp (qrad p _ hr))]
    omega
  · rw [if_neg hr] at eq
    rw [if_neg (mt mem.mpr hr)]
    by_cases hq : qbit (W.word x).val = 0
    · rw [if_pos hq] at eq
      rw [if_pos (q.mp hq)]
      omega
    · rw [if_neg hq] at eq
      rw [if_neg (mt q.mpr hq)]
      omega

theorem cost_le (W : Frame pos ch rs) (hb : Holds box rs)
    (s : Fin 7) (hs : (shape s).image W.word = rad C) (x y : Ix) :
    radCost box x y s ≤ (∑ r ∈ rad C, (wt r.val : ℤ)) +
      ∑ r ∈ rad C, (wt (W.word x + W.word y + r).val : ℤ) := by
  rw [← hs,Finset.sum_image W.inj.injOn,Finset.sum_image W.inj.injOn,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have h := lowW_le W hb (plus (plus x y) r)
  rw [W.add,W.add] at h
  exact add_le_add (lowW_le W hb r) h

theorem not_violates (heavy : Heavy71) (p : Parent C U)
    (W : Frame pos ch rs) (hb : Holds box rs) (x y : Ix)
    (hx : x.1 = 1) (hy : y.1 ≠ 0) :
    violates box x y (wt (W.word x).val) (wt (W.word y).val) ≠ true := by
  intro test
  obtain ⟨s,hs⟩ := one_shape p W
  have dx := demand_le heavy p W hb s hs x (by rw [hx]; decide)
  have dy := demand_le heavy p W hb s hs y hy
  have cost := cost_le W hb s hs x y
  have rwts := rad_weight_sum p
  have trans := translate_sum p (W.word x + W.word y)
  have joint := joint_cut p ch pos (W.word x) (W.word y) (decide (y.1 = 1)) (by
    intro eq
    obtain ⟨g,f⟩ := W.fcoset
    refine ⟨g x.2,g y.2,?_,?_⟩
    · exact (congrArg W.word (show x = (1,x.2) from Prod.ext hx rfl)).trans (f x.2)
    · exact (congrArg W.word (show y = (1,y.2) from Prod.ext (of_decide_eq_true eq) rfl)).trans (f y.2))
  unfold violates at test
  have bad := of_decide_eq_true (List.all_eq_true.mp test s (List.mem_finRange s))
  simp only [decide_eq_true_eq] at joint
  by_cases e : y.1 = 1
  · simp only [if_pos e] at joint bad
    omega
  · simp only [if_neg e] at joint bad
    omega

#check least_le
#check lowW_le
#check twiceLocal_le
#check demand_le
#check cost_le
#check not_violates
#print axioms least_le
#print axioms lowW_le
#print axioms twiceLocal_le
#print axioms demand_le
#print axioms cost_le
#print axioms not_violates

end
end Binary73.F4T1

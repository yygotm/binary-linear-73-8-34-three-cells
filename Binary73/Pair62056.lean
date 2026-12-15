import Binary73.F6Peak55

namespace Binary73.Leaf62056
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51 Coincident52
open Leaf80054 (shifted onSites)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

/-- Nat subtraction extends k by zero at the zero word. On any nonzero word
    its scale is proved in raw_eq_four, using evenness and minimum distance. -/
def k (x : C) : ℤ := (((wt x.val - 34) / 4 : Nat) : ℤ)
def raw (x : C) : ℤ := surplus x - 2 * indic x
def pairTerm (c x : C) : ℤ := k x * k (x+c)
def pairPi (c : C) : ℤ := (∑ x : C, pairTerm c x) / 2

theorem shift_zero (x c : C) : x+c=0 ↔ x=c :=
  ⟨fun h => Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val h)),
   fun h => by subst x; ext i; exact (by decide : ∀ a : F,a+a=0) _⟩

theorem raw_eq_four (p : Parent C U) (x : C) (hx : x≠0) : raw x=4*k x := by
  have hd := p.distance x.val x.property (fun h => hx (Subtype.ext h))
  change 34 ≤ wt x.val at hd
  have ev := p.even x
  have hz := qzero p x
  unfold raw k surplus indic
  split_ifs with q
  · have h := hz.mp q; omega
  · have h := mt hz.mpr q; omega

theorem term_nonneg (c x : C) : 0 ≤ pairTerm c x :=
  mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem term_swap (c x : C) : pairTerm c (x+c)=pairTerm c x := by
  unfold pairTerm; rw [cancel_shift]; exact mul_comm _ _

/-- Sum an invariant weight over one side of a two-colouring interchanged by s. -/
theorem sum_halves {V : Type*} [Fintype V] (s : V ≃ V) (P : V → Prop) [DecidablePred P]
    (w : V → ℤ) (flip : ∀ x, P (s x) ↔ ¬P x) (same : ∀ x,w (s x)=w x) :
    (∑ x,w x)=2*∑ x,if P x then w x else 0 := by
  let A (x : V) : ℤ := if P x then w x else 0
  have each (x : V) : w x = A x + A (s x) := by
    by_cases h : P x <;> simp [A,h,flip x,same x]
  calc
    _ = ∑ x, (A x + A (s x)) := Finset.sum_congr rfl (fun x _ => each x)
    _ = _ := by rw [Finset.sum_add_distrib,s.sum_comp A]; change _ = 2*∑ x,A x; ring

theorem pivot_exists (c : C) (hc : c≠0) : ∃ i : Fin 73,c.val i≠0 := by
  by_contra! h
  exact hc (Subtype.ext (funext h))

/-- Any set bit of c orients every unordered pair uniquely. The exceptional
    pair has its representative 0 on this side and contributes zero. -/
theorem pi_at_pivot (c : C) (i : Fin 73) (hi : c.val i≠0) :
    pairPi c = ∑ x : C, if x.val i=0 ∧ x≠0 then pairTerm c x else 0 := by
  have flip (x : C) : (x+c).val i=0 ↔ x.val i≠0 :=
    (by decide : ∀ a b : F,b≠0 → (a+b=0 ↔ a≠0)) _ _ hi
  have eq := sum_halves (Equiv.addRight c) (fun x : C => x.val i=0) (pairTerm c) flip (term_swap c)
  unfold pairPi
  have half : (∑ x : C,pairTerm c x)/2 = ∑ x : C,if x.val i=0 then pairTerm c x else 0 := by omega
  rw [half]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x=0
  · subst x; simp [pairTerm,k,wt]
  · simp [h]

theorem twice_pi (c : C) (hc : c≠0) : 2*pairPi c=∑ x : C,pairTerm c x := by
  obtain ⟨i,hi⟩ := pivot_exists c hc
  have flip (x : C) : (x+c).val i=0 ↔ x.val i≠0 :=
    (by decide : ∀ a b : F,b≠0 → (a+b=0 ↔ a≠0)) _ _ hi
  have eq := sum_halves (Equiv.addRight c) (fun x : C => x.val i=0) (pairTerm c) flip (term_swap c)
  unfold pairPi
  omega

/-- Deleting the two ordered appearances of {0,c} for an arbitrary scale. -/
theorem punct_product (v : C → ℤ) (c : C) (hc : c≠0) :
    (∑ x : C,(if x=0 then 0 else v x)*(if x+c=0 then 0 else v (x+c))) =
    (∑ x : C,v x*v (x+c))-2*v 0*v c := by
  have one (x : C) :
      (if x=0 then 0 else v x)*(if x+c=0 then 0 else v (x+c)) =
      v x*v (x+c)-(if x=0 then v 0*v c else 0)-(if x=c then v 0*v c else 0) := by
    by_cases z : x=0
    · subst x; simp [hc,Ne.symm hc]
    by_cases e : x=c
    · rw [(shift_zero x c).mpr e,e]; simp [hc,mul_comm]
    · simp [z,e,mt (shift_zero x c).mp e]
  simp_rw [one]
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem raw_zero : raw (0:C) = -36 := by norm_num [raw,surplus,indic,qbit,wt]


theorem raw_correction (p : Parent C U) (c : C) (hc : c≠0) :
    32*pairPi c = (∑ x : C,raw x*raw (x+c))+72*raw c := by
  have t (x : C) : (if x=0 then 0 else raw x)=4*k x := by
    by_cases z : x=0
    · subst x; simp [k,wt]
    · simp [z,raw_eq_four p x z]
  have prod (x : C) : (4*k x)*(4*k (x+c))=16*pairTerm c x := by unfold pairTerm; ring
  have eq := punct_product raw c hc
  simp_rw [t,prod] at eq
  rw [←Finset.mul_sum,←twice_pi c hc,raw_zero] at eq
  omega

/-- A partial transversal of directions, oriented with e on the chosen side.
    The exceptional orbit of directions {0,f} is excluded at both ends. -/
structure RowPacking (pos : Position C U) where
  leaders : Finset pos.Q
  three : leaders.card=3
  special : pos.e∈leaders
  regular : ∀ z∈leaders,z∈D U pos.Q ∧ z≠0 ∧ z≠pos.f
  separate : ∀ z∈leaders,z+pos.f∉leaders

end
end Binary73.Leaf62056

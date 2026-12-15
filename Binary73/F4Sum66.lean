import Binary73.F4Std65
import Binary58.Transforms

namespace Binary73.F4Sum66
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {C : BinaryCode 73} {U : Submodule F C}
variable {pos : Position C U} {ch : Chart C U} {pts : Fin 8 → Word 4}

/-- The two words are evaluated on the given eight occurrences and the
    corresponding five physical sites. 8 - 2n = -2(5 - 2w). -/
theorem odd_balance (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) (i : Fin 8) :
    wt (fun t => lin (oddLabel i) (pts t)) + 2 * wt (values (fam.sites i) pos.f) = 9 := by
  have out := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  have coeff := (ordinary_D_row p ch pos.comp pos.aligned pos.f pos.fn pos.fD out
    fam.sites fam.blocks).1 i
  let x : Word 8 := fun t => lin (oddLabel i) (pts t)
  let y : Word 5 := values (fam.sites i) pos.f
  have eq : signed Finset.univ x = -2 * signed Finset.univ y :=
    (row.spectrum (oddLabel i)).trans coeff
  simp only [signed_univ] at eq
  change (8 : ℤ) - 2 * (wt x : ℤ) = -2 * (5 - 2 * (wt y : ℤ)) at eq
  change wt x + 2 * wt y = 9
  omega

theorem odd_evaluation (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) (i : Fin 8) :
    lin (oddLabel i) (∑ t, pts t) = 1 := by
  let x : Word 8 := fun t => lin (oddLabel i) (pts t)
  have balance : wt x + 2 * wt (values (fam.sites i) pos.f) = 9 := odd_balance p fam row i
  have odd : wt x % 2 = 1 := by omega
  rw [map_sum]
  change (∑ t, x t) = (1 : F)
  rw [parityWeight]
  change ((wt x : ℕ) : ZMod 2) = 1
  rw [← ZMod.natCast_mod (wt x) 2, odd, Nat.cast_one]

/-- Label 1 is the low bit. The other three tests add one further coordinate. -/
private theorem reads : ∀ x : Word 4,
    dot (smallWord 1) x = x 0 ∧ dot (smallWord 3) x = x 0 + x 1 ∧
    dot (smallWord 5) x = x 0 + x 2 ∧ dot (smallWord 9) x = x 0 + x 3 := by
  decide +kernel

theorem physical_sum (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) : (∑ t, pts t) = smallWord 1 := by
  let x := ∑ t, pts t
  have test (i : Fin 8) : dot (smallWord (oddLabel i)) x = 1 :=
    (lin_dot (oddLabel i) x).symm.trans (odd_evaluation p fam row i)
  obtain ⟨a,b,c,d⟩ := reads x
  have low : x 0 = 1 := a.symm.trans (test 0)
  have cancel (y : F) (h : x 0 + y = 1) : y = 0 :=
    add_left_cancel (h.trans ((add_zero (x 0)).trans low).symm)
  have one : x 1 = 0 := cancel _ (b.symm.trans (test 1))
  have two : x 2 = 0 := cancel _ (c.symm.trans (test 2))
  have three : x 3 = 0 := cancel _ (d.symm.trans (test 4))
  change x = smallWord 1
  rw [show smallWord 1 = (![1,0,0,0] : Word 4) by decide]
  funext k
  fin_cases k
  · exact low
  · exact one
  · exact two
  · exact three

/-- Identify the old label with the weight-40 point of any spectrum for U. -/
theorem chart_sum_v (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) (sp : Spectrum C U) :
    ch.a (∑ t, pts t) = sp.v := by
  rw [physical_sum p fam row]
  change param ch.a 1 = sp.v
  have ww := ch.w 1
  have h := sp.profile (param ch.a 1)
  change wt _ = 40 at ww
  by_contra ne
  rw [ww, if_neg ne] at h
  split_ifs at h <;> omega

theorem standard_sum (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) (P : Placement pts) :
    (∑ t, place P.L P.b (pts t)) = P.L (smallWord 1) := by
  rw [sum_eight, physical_sum p fam row]

/-- The list starts at vertex 0. Equal points contribute repeatedly. -/
def profileList (P : Placement pts) : List ℕ :=
  List.ofFn fun i : Fin (P.n+1) => freq (place P.L P.b ∘ pts) (vertex i.val)

private def weighted : ℕ → List ℕ → Word 4
  | _, [] => 0
  | k, w :: ws => w • vertex k + weighted (k+1) ws

private theorem weighted_ofFn (n : ℕ) : ∀ (k : ℕ) (w : Fin n → ℕ),
    weighted k (List.ofFn w) = ∑ i, w i • vertex (i.val + k) := by
  induction n with
  | zero => intro k w; simp [weighted]
  | succ n ih =>
    intro k w
    rw [List.ofFn_succ, weighted, ih, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_add]
    apply congrArg (fun z : Word 4 => w 0 • vertex k + z)
    apply Finset.sum_congr rfl
    intro i _
    rw [show i.val + (k+1) = i.succ.val + k by rw [Fin.val_succ]; omega]

private theorem group_occurrences (P : Placement pts) :
    (∑ t, place P.L P.b (pts t)) = weighted 0 (profileList P) := by
  let A := place P.L P.b
  let f (x : Word 4) := freq pts x • A x
  calc
    _ = ∑ x ∈ suppPts pts, f x :=
      Finset.sum_comp (s := Finset.univ) (fun x => A x) pts
    _ = ∑ x : ↥(suppPts pts), f x.val := (Finset.sum_coe_sort (suppPts pts) f).symm
    _ = ∑ i, f (P.order i).val := (P.order.sum_comp (fun x => f x.val)).symm
    _ = ∑ i : Fin (P.n+1), freq (A ∘ pts) (vertex i.val) • vertex i.val := by
      apply Finset.sum_congr rfl
      intro i _
      change freq pts (P.order i).val • place P.L P.b (P.order i).val =
        freq (place P.L P.b ∘ pts) (vertex i.val) • vertex i.val
      rw [P.send i, P.weights i]
    _ = _ := by
      unfold profileList
      rw [weighted_ofFn] <;> rfl

def SumLabels (l : List ℕ) (v : Word 4) : Prop :=
  (l = [4,1,1,1,1] ∧ v = smallWord 15) ∨
  (l = [3,3,1,1] ∧ v = smallWord 7) ∨
  (l = [4,2,1,1] ∧ v = smallWord 6) ∨
  (l = [5,2,1] ∧ v = smallWord 2) ∨
  (l = [4,3,1] ∧ v = smallWord 3)

/-- Only five closed weighted sums, after grouping the actual occurrences. -/
theorem sum_labels (P : Placement pts) :
    SumLabels (profileList P) (∑ t, place P.L P.b (pts t)) := by
  rw [group_occurrences P]
  have cases5 : OrderedFive (profileList P) := P.pattern
  generalize profileList P = l at cases5 ⊢
  rcases cases5 with rfl | rfl | rfl | rfl | rfl <;> unfold SumLabels <;> decide +kernel

/-- All equalities refer to the given witness, even when weights are tied. -/
structure EightSums (ch : Chart C U) (pts : Fin 8 → Word 4) (P : Placement pts) : Prop where
  original : (∑ t, pts t) = smallWord 1
  physical : ∀ sp : Spectrum C U, ch.a (∑ t, pts t) = sp.v
  standard : (∑ t, place P.L P.b (pts t)) = P.L (smallWord 1)
  labels : SumLabels (profileList P) (P.L (smallWord 1))

theorem sums_at_placement (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) (P : Placement pts) : EightSums ch pts P := by
  have h := standard_sum p fam row P
  refine ⟨physical_sum p fam row, chart_sum_v p fam row, h, ?_⟩
  rw [← h]
  exact sum_labels P

theorem sums_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧ EightSums ch pts P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport⟩ :=
    standard_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,
    sums_at_placement (cell_iff.mp cell).1 fam row P⟩

#check odd_balance
#check odd_evaluation
#check physical_sum
#check chart_sum_v
#check standard_sum
#check sum_labels
#check sums_at_placement
#check sums_of_leaf
#print axioms odd_balance
#print axioms odd_evaluation
#print axioms physical_sum
#print axioms chart_sum_v
#print axioms standard_sum
#print axioms sum_labels
#print axioms sums_at_placement
#print axioms sums_of_leaf

end
end Binary73.F4Sum66

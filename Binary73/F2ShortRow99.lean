import Binary73.F3EPairs93
import Binary73.Profile52

/- Direct route. No normalization of the eight signs, no f-row table.
   F3EPairs93 supplies row identities polymorphic in k, n and S. -/
namespace Binary73.F2Short99
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Point93 F3Transport93 F3Diff93 F3Columns93 F3EPairs93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral weight_cap)
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

def signs206 (i j : Fin 8) (b : Fin 256) (t : Fin 8) : ℤ :=
  (if t = i ∨ t = j then 1 else 5) * maskSigns b t

theorem tag_pair (tag : Fin 8 → Kind) (two : tally tag .F = 2) (noneE : tally tag .E = 0) :
    ∃ i j : Fin 8, i < j ∧ ∀ t, tag t = if t = i ∨ t = j then .F else .T := by
  unfold tally at two noneE
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp two
  have atF (t : Fin 8) : tag t = .F ↔ t = u ∨ t = v := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = .F) ↔ t = u ∨ t = v := by
      rw [eq,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  have form (t : Fin 8) : tag t = if t = u ∨ t = v then .F else .T := by
    have no : tag t ≠ .E := by
      intro h
      have mem : t ∈ Finset.univ.filter (fun a => tag a = .E) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [Finset.card_eq_zero.mp noneE] at mem
      exact Finset.notMem_empty _ mem
    split_ifs with h
    · exact (atF t).mpr h
    · have nf := (atF t).not.mpr h
      cases ht : tag t with
      | F => exact (nf ht).elim
      | E => exact (no ht).elim
      | T => rfl
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨u,v,h,form⟩
  · refine ⟨v,u,h,fun t => ?_⟩
    simpa only [or_comm] using form t

noncomputable section
open scoped Classical
variable {C : BinaryCode 73} {U : Submodule F C} {pos : Position C U} {ch : Chart C U}

def oneCount (ch : Chart C U) (pos : Position C U) (i : Fin 7) : ℕ :=
  ((blockSize ch (label7 i)).filter (fun j => pos.e.val.val j = 1)).card

theorem size_eq (p : Parent C U) (ch : Chart C U) (i : Fin 7) :
    (blockSize ch (label7 i)).card = smallSize i := by
  have card := physical_block_table p ch _ (label7 i) (labForm_val ch (label7 i))
  exact card.trans ((by decide +kernel : ∀ t : Fin 7,
    Coincident52.cardinal (label7 t) = smallSize t) i)

theorem count_le (p : Parent C U) (ch : Chart C U) (pos : Position C U) (i : Fin 7) :
    oneCount ch pos i ≤ smallSize i := by
  rw [← size_eq p ch i]
  unfold oneCount
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem signed_sites (p : Parent C U) (ch : Chart C U) (pos : Position C U) (i : Fin 7) :
    (∑ j ∈ blockSize ch (label7 i), sign (pos.e.val.val j)) =
      (smallSize i : ℤ) - 2 * (oneCount ch pos i : ℤ) := by
  have val (a : F) : sign a = 1 - 2 * (if a = 1 then 1 else 0 : ℤ) :=
    (by decide : ∀ t : F, sign t = 1 - 2 * (if t = 1 then 1 else 0 : ℤ)) a
  rw [← size_eq p ch i]
  simp only [val, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole, oneCount] <;> norm_num

theorem even_counts (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (nz : pos.e ≠ 0) (i : Fin 7) :
    nFour (mult ch pos.e.val) (-1) i = 4 * (oneCount ch pos i : ℤ) := by
  have wtEq (j : Label) :
      fullRow (qbit pos.e.val.val) (mult ch pos.e.val) j =
        (wt (pos.e.val.val + (param ch.a j).val.val) : ℤ) :=
    (weight_split p ch pos.comp pos.e nz 0 (zero_phase p ch pos pos.e pos.eD) j).symm
  have eq : spectral (qbit pos.e.val.val) (mult ch pos.e.val) (label7 i) =
      16 * ((smallSize i : ℤ) - 2 * (oneCount ch pos i : ℤ)) := by
    unfold spectral
    simp_rw [wtEq]
    rw [← signed_sites p ch pos i]
    exact walsh_index p ch pos.e.val (labForm ch (label7 i)) (label7 i)
      (labForm_val ch (label7 i))
  have ah : Ahat (qbit pos.e.val.val) 0 (label7 i) = 2 * halfA (-1) i := by
    have h := alpha_hat p pos (eDir pos) nz i
    have a : alphaSign pos (eDir pos) = -1 := by
      unfold alphaSign
      rw [if_neg (show (eDir pos).val ≠ pos.f from pos.ne)]
    rw [a] at h
    exact h
  rw [spectral_expand,ah] at eq
  change 2 * (smallSize i : ℤ) +
    hat (fun j => (mult ch pos.e.val j : ℤ)) (label7 i) + halfA (-1) i = _
  omega

/-- The sign mask encodes just the given sites. There is no gauge condition. -/
theorem real_row (p : Parent C U) (fam : Family pos ch)
    (two : tally fam.tag .F = 2) (noneE : tally fam.tag .E = 0) :
    ∃ i j : Fin 8, i < j ∧ ∃ b : Fin 256,
      EData (mult ch pos.e.val) (oneCount ch pos) (signs206 i j b) := by
  obtain ⟨i,j,lt,tags⟩ := tag_pair fam.tag two noneE
  obtain ⟨b,hb⟩ := cube.surjective (fun t => pointD fam t (eDir pos))
  have nz : pos.e ≠ 0 := by
    intro eq
    have h := pos.eight
    rw [eq] at h
    simp [outer] at h
  have odd : HasOdd (mult ch pos.e.val) (signs206 i j b) := by
    intro t
    have law : hat (fun a => (mult ch pos.e.val a : ℤ)) (oddLabel t) =
        -2 * score (fam.sites t) pos.e := (old_laws p fam (eDir pos) nz t).2
    have sb : maskSigns b t = sign (pointD fam t (eDir pos)) :=
      congrArg sign (congrFun hb t)
    rw [law,e_score,signs206,sb,tags t]
    split_ifs <;> rfl
  have massEq : (∑ j, (mult ch pos.e.val j : ℤ)) = 20 := by
    have eq : targetMass pos (eDir pos) = 20 := by
      unfold targetMass
      rw [if_neg (show (eDir pos).val ≠ pos.f from pos.ne),
        if_pos (show (eDir pos).val = pos.e from rfl)]
    exact (old_laws p fam (eDir pos) nz 0).1.trans eq
  have eqs := even_counts p ch pos nz
  exact ⟨i,j,lt,b,assemble_data _ _ _ massEq
    ((list_of_row _ _).trans (exact_counts _ _ _ (count_le p ch pos) eqs)) eqs (invert_exact odd)⟩

/-- This is the only application of Heavy71 on the direct route. -/
theorem cap_e (heavy : Heavy71) (p : Parent C U) (ch : Chart C U)
    (pos : Position C U) (j : Label) : mult ch pos.e.val j ≤ 6 := by
  have h := weight_cap heavy p (full_parent p pos.e pos.eight) (pos.e.val + (param ch.a j).val)
  change wt (pos.e.val.val + (param ch.a j).val.val) ≤ 58 at h
  unfold mult
  omega

end

#check tag_pair
#check size_eq
#check count_le
#check signed_sites
#check even_counts
#check real_row
#check cap_e
#print axioms tag_pair
#print axioms size_eq
#print axioms count_le
#print axioms signed_sites
#print axioms even_counts
#print axioms real_row
#print axioms cap_e
end Binary73.F2Short99

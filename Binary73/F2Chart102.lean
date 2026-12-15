import Binary73.F2Book102

namespace Binary73.F2E3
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

open F2E1 (atCode Pull Stable recover_index)
open F2E2 (ordered_pair)

abbrev Shape (r s h w : Fin 8) : Prop :=
  (r = 1 ∧ s = 2 ∧ h = 3 ∧ w = 4) ∨
  (r = 1 ∧ s = 2 ∧ h = 4 ∧ w = 6) ∨
  (r = 1 ∧ s = 2 ∧ h = 4 ∧ w = 7) ∨
  (r = 2 ∧ s = 1 ∧ h = 3 ∧ w = 4) ∨
  (r = 2 ∧ s = 1 ∧ h = 3 ∧ w = 5) ∨
  (r = 2 ∧ s = 1 ∧ h = 4 ∧ w = 5) ∨
  (r = 2 ∧ s = 1 ∧ h = 4 ∧ w = 6)

abbrev Law (i j k l d : Fin 8) (c : Recipe) : Prop :=
  let n := c.2.2.2.2
  let m := atCode n
  Shape c.1 c.2.1 c.2.2.1 c.2.2.2.1 ∧ m 0 = 0 ∧ m 1 = 1 ∧
  (∀ x : Label, x ∈ ({0,1,2,3} : Finset Label) → m x ∈ ({0,1,2,3} : Finset Label)) ∧
  (∀ x : Label, ∃ y : Label, m y = x) ∧
  (∀ x y : Label, m (x ^^^ y) = m x ^^^ m y) ∧
  ((Pull n i 0 ∧ Pull n j c.1) ∨ (Pull n j 0 ∧ Pull n i c.1)) ∧
  ((Pull n k c.2.1 ∧ Pull n l c.2.2.1 ∧ Pull n d c.2.2.2.1) ∨
   (Pull n k c.2.1 ∧ Pull n d c.2.2.1 ∧ Pull n l c.2.2.2.1) ∨
   (Pull n l c.2.1 ∧ Pull n k c.2.2.1 ∧ Pull n d c.2.2.2.1) ∨
   (Pull n l c.2.1 ∧ Pull n d c.2.2.1 ∧ Pull n k c.2.2.2.1) ∨
   (Pull n d c.2.1 ∧ Pull n k c.2.2.1 ∧ Pull n l c.2.2.2.1) ∨
   (Pull n d c.2.1 ∧ Pull n l c.2.2.1 ∧ Pull n k c.2.2.2.1))

abbrev Part (i : Fin 8) : Prop :=
  ∀ j : Fin 8, i < j → ∀ k l : Fin 8, k < l → ∀ d : Fin 8, l < d →
    k ≠ i → k ≠ j → l ≠ i → l ≠ j → d ≠ i → d ≠ j → Law i j k l d (pick i j k l d)

/- Separate the decidability of a single Law from the finite sweep.
   Build the conjunction and the six E alternatives in small pieces.
   Each leaf uses the ordinary constructive instance for that proposition. -/
private def andD {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∧ q) := by
  letI : Decidable p := dp
  letI : Decidable q := dq
  infer_instance

private def orD {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∨ q) := by
  letI : Decidable p := dp
  letI : Decidable q := dq
  infer_instance

private def lawD (i j k l d : Fin 8) (c : Recipe) : Decidable (Law i j k l d c) := by
  unfold Law
  refine andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_
    (orD ?_ (orD ?_ (orD ?_ (orD ?_ (orD ?_ ?_)))))))))))
  all_goals infer_instance

private def entryOK (i j k l d : Fin 8) : Bool :=
  if i < j ∧ k < l ∧ l < d ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ d ≠ i ∧ d ≠ j then
    @decide (Law i j k l d (pick i j k l d)) (lawD i j k l d (pick i j k l d))
  else true

private abbrev Flat (i : Fin 8) : Prop :=
  ∀ j k l d : Fin 8, entryOK i j k l d = true

private theorem part_of_flat {i : Fin 8} (ok : Flat i) : Part i := by
  intro j ij k l kl d ld ki kj li lj di dj
  have legal : i < j ∧ k < l ∧ l < d ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ d ≠ i ∧ d ≠ j :=
    ⟨ij,kl,ld,ki,kj,li,lj,di,dj⟩
  have h := ok j k l d
  unfold entryOK at h
  rw [if_pos legal] at h
  exact @of_decide_eq_true _ (lawD i j k l d (pick i j k l d)) h

private theorem part0 : Part 0 := part_of_flat (i := 0) (by decide +kernel)
private theorem part1 : Part 1 := part_of_flat (i := 1) (by decide +kernel)
private theorem part2 : Part 2 := part_of_flat (i := 2) (by decide +kernel)
private theorem part3 : Part 3 := part_of_flat (i := 3) (by decide +kernel)
private theorem part4 : Part 4 := part_of_flat (i := 4) (by decide +kernel)
private theorem part5 : Part 5 := part_of_flat (i := 5) (by decide +kernel)
private theorem part6 : Part 6 := part_of_flat (i := 6) (by decide +kernel)
private theorem part7 : Part 7 := part_of_flat (i := 7) (by decide +kernel)

theorem book_checked (i : Fin 8) : Part i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 :=
    (by decide : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) i
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7

def pattern (r s h w t : Fin 8) : Kind :=
  if t = 0 ∨ t = r then .F else if t = s ∨ t = h ∨ t = w then .E else .T

theorem ordered_three (tag : Fin 8 → Kind) (three : tally tag .E = 3) :
    ∃ k l d : Fin 8, k < l ∧ l < d ∧ ∀ t, tag t = .E ↔ t = k ∨ t = l ∨ t = d := by
  unfold tally at three
  obtain ⟨u,v,w,uv,uw,vw,eq⟩ := Finset.card_eq_three.mp three
  have he (t : Fin 8) : tag t = .E ↔ t = u ∨ t = v ∨ t = w := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = .E) ↔ t = u ∨ t = v ∨ t = w := by
      rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  rcases lt_or_gt_of_ne uv with h|h
  · rcases lt_or_gt_of_ne vw with a|a
    · exact ⟨u,v,w,h,a,he⟩
    rcases lt_or_gt_of_ne uw with b|b
    · refine ⟨u,w,v,b,a,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
    · refine ⟨w,u,v,b,h,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
  · rcases lt_or_gt_of_ne uw with a|a
    · refine ⟨v,u,w,h,a,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
    rcases lt_or_gt_of_ne vw with b|b
    · refine ⟨v,w,u,b,a,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]
    · refine ⟨w,v,u,b,h,?_⟩
      intro t; rw [he] <;> simp only [or_assoc, or_left_comm, or_comm]

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

private theorem word_xor (ch : Chart C U) (i j : Label) :
    smallWord (i ^^^ j) = smallWord i + smallWord j := by
  apply ch.a.injective
  rw [map_add]
  exact chart_xor ch.a i j

theorem realize (p : Parent C U) (ch : Chart C U) {i j k l d : Fin 8} {c : Recipe}
    (ok : Law i j k l d c) :
    ∃ G : Word 4 ≃ᵃ[F] Word 4, Stable ch G ∧
      ∀ x : Label, G.linear (smallWord x) = smallWord (atCode c.2.2.2.2 x) := by
  obtain ⟨_,h0,h1,hK,surj,hadd,_,_⟩ := ok
  let m := atCode c.2.2.2.2
  let f (x : Word 4) := smallWord (m (Example50.enumSmall.symm x))
  have readF (i : Label) : f (smallWord i) = smallWord (m i) := by
    change smallWord (m (Example50.enumSmall.symm (Example50.enumSmall i))) = _
    rw [Equiv.symm_apply_apply]
  have addF (x y : Word 4) : f (x+y) = f x + f y := by
    obtain ⟨a,rfl⟩ := Example50.enumSmall.surjective x
    obtain ⟨b,rfl⟩ := Example50.enumSmall.surjective y
    change f (smallWord a + smallWord b) = f (smallWord a) + f (smallWord b)
    rw [← word_xor ch a b, readF (a ^^^ b), readF a, readF b]
    unfold m
    rw [hadd a b,word_xor ch]
  have zeroF : f 0 = 0 := by
    have e := readF 0
    unfold m at e
    rw [h0, show smallWord 0 = 0 by decide] at e
    exact e
  let L : Word 4 →ₗ[F] Word 4 :=
    { toFun := f
      map_add' := addF
      map_smul' := by
        intro r x
        change f (r • x) = r • f x
        rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) r with rfl | rfl <;> simp [zeroF] }
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨a,rfl⟩ := Example50.enumSmall.surjective y
    obtain ⟨b,hb⟩ := surj a
    exact ⟨smallWord b, (readF b).trans (congrArg smallWord hb)⟩
  let M := LinearEquiv.ofBijective L (Finite.surjective_iff_bijective.mp sur)
  refine ⟨place M 0,⟨(readF 1).trans (congrArg smallWord h1),?_⟩,readF⟩
  intro x hx
  rw [oldK,chartK_eq p ch] at hx ⊢
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨m a,hK a ha,(readF a).symm⟩

theorem charts (p : Parent C U) (fam : Family pos ch)
    (two : tally fam.tag .F = 2) (three : tally fam.tag .E = 3) :
    ∃ (r s h w : Fin 8) (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8),
      Shape r s h w ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern r s h w t := by
  obtain ⟨i,j,ij,hF⟩ := ordered_pair fam.tag .F two
  obtain ⟨k,l,d,kl,ld,hE⟩ := ordered_three fam.tag three
  have dis (x : Fin 8) (hx : x = k ∨ x = l ∨ x = d) : ¬(x = i ∨ x = j) := by
    intro a
    have eq := ((hF x).mpr a).symm.trans ((hE x).mpr hx)
    cases eq
  have dk := dis k (.inl rfl)
  have dl := dis l (.inr (.inl rfl))
  have dd := dis d (.inr (.inr rfl))
  let c := pick i j k l d
  have ok : Law i j k l d c := book_checked i j ij k l kl d ld
    (fun e => dk (.inl e)) (fun e => dk (.inr e)) (fun e => dl (.inl e)) (fun e => dl (.inr e))
    (fun e => dd (.inl e)) (fun e => dd (.inr e))
  obtain ⟨G,st,readG⟩ := realize p ch ok
  obtain ⟨idx,dual⟩ := odd_equiv G st.fixes
  obtain ⟨shape,_,_,_,_,_,hf,he⟩ := ok
  refine ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = c.1 := by
    rw [hF]
    rcases hf with ⟨hi,hj⟩|⟨hj,hi⟩
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  have ee : fam.tag (idx t) = .E ↔ t = c.2.1 ∨ t = c.2.2.1 ∨ t = c.2.2.2.1 := by
    rw [hE]
    rcases he with ⟨hk,hl,hd⟩|⟨hk,hd,hl⟩|⟨hl,hk,hd⟩|⟨hl,hd,hk⟩|⟨hd,hk,hl⟩|⟨hd,hl,hk⟩
    all_goals
      rw [← recover_index dual readG hk,← recover_index dual readG hl,← recover_index dual readG hd,
        idx.injective.eq_iff,idx.injective.eq_iff,idx.injective.eq_iff] <;> simp only [or_assoc, or_left_comm, or_comm]
  unfold pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact ee.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | E => exact (b (ee.mp eq)).elim
    | T => rfl



#check book_checked
#check ordered_three
#check realize
#check charts
#print axioms book_checked
#print axioms ordered_three
#print axioms realize
#print axioms charts

end
end Binary73.F2E3

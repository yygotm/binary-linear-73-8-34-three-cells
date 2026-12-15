import Binary73.F2Chart101

namespace Binary73.F2E6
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

abbrev Shape (r : Fin 8) : Prop := r = 1 ∨ r = 2
abbrev Recipe := Fin 8 × ℕ
def pattern (r t : Fin 8) : Kind := if t = 0 ∨ t = r then .F else .E

/-- For i < j the row index is i, the offset is j-i-1. -/
def book : List (List Recipe) := [
  [(1,0xfedcba9876543210),(2,0xfedcba9876543210),(1,0xdcfeba9854763210),(2,0xfedc7654ba983210),(1,0xdcfe98ba76543210),(2,0xba98fedc76543210),(1,0xfedc98ba54763210)],
  [(1,0xcdefba9845673210),(2,0xefdcab9867542310),(1,0xcdef89ab76543210),(2,0xefdc6754ab982310),(1,0xfedc89ab45673210),(2,0xab98efdc67542310)],
  [(1,0xefcdba9867453210),(2,0xab89efcd76543210),(1,0xefcd98ba45673210),(2,0xefcd6745ba983210),(1,0xcdef98ba67453210)],
  [(1,0xefcd89ab54763210),(2,0xba89fecd67542310),(1,0xdcfe89ab67453210),(2,0xfecd7645ab982310)],
  [(1,0xefcdab8976543210),(2,0xefcdab8976543210),(1,0xcdefab8954763210)],
  [(1,0xdcfeab8945673210),(2,0xfecdba8967542310)],
  [(1,0xfedcab8967453210)]]

def pick (i j : Fin 8) : Recipe :=
  (((book[i.val]?).getD [])[j.val - i.val - 1]?).getD (0,0)

abbrev Law (i j : Fin 8) (c : Recipe) : Prop :=
  let n := c.2
  let m := atCode n
  Shape c.1 ∧ m 0 = 0 ∧ m 1 = 1 ∧
  (∀ x : Label, x ∈ ({0,1,2,3} : Finset Label) → m x ∈ ({0,1,2,3} : Finset Label)) ∧
  (∀ x : Label, ∃ y : Label, m y = x) ∧
  (∀ x y : Label, m (x ^^^ y) = m x ^^^ m y) ∧
  ((Pull n i 0 ∧ Pull n j c.1) ∨ (Pull n j 0 ∧ Pull n i c.1))

private def andD {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∧ q) := by
  letI : Decidable p := dp
  letI : Decidable q := dq
  infer_instance

private def lawD (i j : Fin 8) (c : Recipe) : Decidable (Law i j c) := by
  unfold Law
  refine andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ (andD ?_ ?_)))))
  all_goals infer_instance

private def entryOK (i j : Fin 8) : Bool :=
  if i < j then @decide (Law i j (pick i j)) (lawD i j (pick i j)) else true

theorem book_checked (i j : Fin 8) (ij : i < j) : Law i j (pick i j) := by
  have h := (by decide +kernel : ∀ x y : Fin 8, entryOK x y = true) i j
  rw [entryOK,if_pos ij] at h
  exact @of_decide_eq_true _ (lawD i j (pick i j)) h

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

private theorem word_xor (ch : Chart C U) (i j : Label) :
    smallWord (i ^^^ j) = smallWord i + smallWord j := by
  apply ch.a.injective
  rw [map_add]
  exact chart_xor ch.a i j

theorem realize (p : Parent C U) (ch : Chart C U) {i j : Fin 8} {c : Recipe}
    (ok : Law i j c) :
    ∃ G : Word 4 ≃ᵃ[F] Word 4, Stable ch G ∧
      ∀ x : Label, G.linear (smallWord x) = smallWord (atCode c.2 x) := by
  obtain ⟨_,h0,h1,hK,surj,hadd,_⟩ := ok
  let m := atCode c.2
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
    (two : tally fam.tag .F = 2) (noneT : tally fam.tag .T = 0) :
    ∃ (r : Fin 8) (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8),
      Shape r ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern r t := by
  obtain ⟨i,j,ij,hF⟩ := ordered_pair fam.tag .F two
  let c := pick i j
  have ok : Law i j c := book_checked i j ij
  obtain ⟨G,st,readG⟩ := realize p ch ok
  obtain ⟨idx,dual⟩ := odd_equiv G st.fixes
  obtain ⟨shape,_,_,_,_,_,hf⟩ := ok
  refine ⟨c.1,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = c.1 := by
    rw [hF]
    rcases hf with ⟨hi,hj⟩|⟨hj,hi⟩
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  unfold pattern
  split_ifs with a
  · exact ef.mpr a
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | E => rfl
    | T =>
      have mem : idx t ∈ Finset.univ.filter (fun i => fam.tag i = .T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (idx t),eq⟩
      unfold tally at noneT
      rw [Finset.card_eq_zero.mp noneT] at mem
      exact (Finset.notMem_empty _ mem).elim

#check book_checked
#check realize
#check charts
#print axioms book_checked
#print axioms realize
#print axioms charts

end
end Binary73.F2E6

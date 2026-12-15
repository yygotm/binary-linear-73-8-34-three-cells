import Binary73.F4Support64
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Binary73.F4Std65
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- The standard simplex is read in the bit order used by smallWord. -/
def vertex : ℕ → Word 4
  | 0 => 0
  | k + 1 => bits (2^k)

theorem vertex_labels : ∀ i : Fin 5,
    vertex i.val = smallWord ((![0,1,2,4,8] : Fin 5 → Label) i) := by decide

private theorem vertex_succ : ∀ i : Fin 4,
    vertex (i.val + 1) = Pi.single i (1 : F) := by decide

def place (L : Word 4 ≃ₗ[F] Word 4) (b : Word 4) : Word 4 ≃ᵃ[F] Word 4 :=
  AffineEquiv.ofLinearEquiv L 0 b

theorem place_apply (L : Word 4 ≃ₗ[F] Word 4) (b x : Word 4) :
    place L b x = L x + b := by
  change L (x - 0) + b = L x + b
  rw [sub_zero]

theorem place_linear (L : Word 4 ≃ₗ[F] Word 4) (b : Word 4) :
    (place L b).linear = L := rfl

/-- Match the two indexed bases of their spans, then extend by complements. -/
private theorem extend_vectors {n : ℕ} {u v : Fin n → Word 4}
    (hu : LinearIndependent F u) (hv : LinearIndependent F v) :
    ∃ L : Word 4 ≃ₗ[F] Word 4, ∀ i, L (u i) = v i := by
  let f := (Module.Basis.span hu).equiv (Module.Basis.span hv) (Equiv.refl (Fin n))
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨L, fun i => ?_⟩
  simpa only [f, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.coe_span_apply]
    using (hL (Module.Basis.span hu i)).symm

/-- A prescribed order is allowed, including any ordering within a tie. -/
theorem send_ordered {n : ℕ} (hn : n ≤ 4) (p : Fin (n+1) → Word 4)
    (ind : AffineIndependent F p) :
    ∃ L : Word 4 ≃ₗ[F] Word 4, ∀ i : Fin (n+1),
      place L (-(L (p 0))) (p i) = vertex i.val := by
  let tailIdx (i : Fin n) : {j : Fin (n+1) // j ≠ 0} := ⟨i.succ, Fin.succ_ne_zero i⟩
  have inj : Function.Injective tailIdx := by
    intro i j h
    exact (Fin.succ_injective n) (congrArg Subtype.val h)
  have diffs : LinearIndependent F (fun i : Fin n => p i.succ - p 0) :=
    ((affineIndependent_iff_linearIndependent_vsub F p 0).mp ind).comp tailIdx inj
  have units : LinearIndependent F (fun i : Fin n => (Pi.single (i.castLE hn) 1 : Word 4)) :=
    (Pi.linearIndependent_single_one (Fin 4) F).comp (Fin.castLE hn) (Fin.castLE_injective hn)
  obtain ⟨L,hL⟩ := extend_vectors diffs units
  refine ⟨L, ?_⟩
  intro i
  rw [place_apply, ← sub_eq_add_neg, ← map_sub]
  cases i using Fin.cases with
  | zero =>
    change L (p 0 - p 0) = 0
    rw [sub_self, map_zero]
  | succ j => exact (hL j).trans (vertex_succ (j.castLE hn)).symm

/-- The five lists here have an order, unlike a multiset. -/
def OrderedFive (l : List ℕ) : Prop :=
  l = [4,1,1,1,1] ∨ l = [3,3,1,1] ∨ l = [4,2,1,1] ∨
  l = [5,2,1] ∨ l = [4,3,1]

private theorem choose_weights (pts : Fin 8 → Word 4) (h : FiveShapes pts) :
    ∃ (n : ℕ) (w : Fin (n+1) → ℕ), n ≤ 4 ∧
      (∀ i j, i ≤ j → w j ≤ w i) ∧ OrderedFive (List.ofFn w) ∧
      supportProfile pts = (List.ofFn w : Multiset ℕ) := by
  rcases h with h | h | h | h | h
  · refine ⟨4, ![4,1,1,1,1], by decide, by decide, ?_, h⟩
    left; decide
  · refine ⟨3, ![3,3,1,1], by decide, by decide, ?_, h⟩
    right; left; decide
  · refine ⟨3, ![4,2,1,1], by decide, by decide, ?_, h⟩
    right; right; left; decide
  · refine ⟨2, ![5,2,1], by decide, by decide, ?_, h⟩
    right; right; right; left; decide
  · refine ⟨2, ![4,3,1], by decide, by decide, ?_, h⟩
    right; right; right; right; decide

/-- Remove one preimage for each requested weight. Erasing the chosen
    point before the next step also handles repeated weights. -/
private theorem lift_order (f : Word 4 → ℕ) (n : ℕ) :
    ∀ (w : Fin n → ℕ) (s : Multiset (Word 4)),
      s.map f = (List.ofFn w : Multiset ℕ) →
      ∃ p : Fin n → Word 4, (List.ofFn p : Multiset (Word 4)) = s ∧
        ∀ i, f (p i) = w i := by
  induction n with
  | zero =>
    intro w s h
    rw [List.ofFn_zero, Multiset.coe_nil, Multiset.map_eq_zero] at h
    refine ⟨fun _ => 0, ?_, fun i => Fin.elim0 i⟩
    rw [List.ofFn_zero, Multiset.coe_nil, h]
  | succ n ih =>
    intro w s h
    rw [List.ofFn_succ, ← Multiset.cons_coe] at h
    obtain ⟨x,hx,fx,tail⟩ := (Multiset.map_eq_cons _ _ _ _).mpr h
    obtain ⟨p,hp,fp⟩ := ih (fun i => w i.succ) (s.erase x) tail
    let q : Fin (n+1) → Word 4 := Fin.cons x p
    refine ⟨q, ?_, ?_⟩
    · have headEq : q 0 = x := Fin.cons_zero ..
      have tailEq : (fun i : Fin n => q i.succ) = p := funext fun i => Fin.cons_succ ..
      rw [List.ofFn_succ, headEq, tailEq, ← Multiset.cons_coe, hp, Multiset.cons_erase hx]
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [q, Fin.cons_zero] using fx
      | succ j => simpa only [q, Fin.cons_succ] using fp j

/-- This is a bijection onto the distinct original points, never onto a
    newly chosen support with the same multiplicity profile. -/
theorem order_support (pts : Fin 8 → Word 4) (h : FiveShapes pts) :
    ∃ (n : ℕ) (e : Fin (n+1) ≃ ↥(suppPts pts)), n ≤ 4 ∧
      Antitone (fun i => freq pts (e i).val) ∧
      OrderedFive (List.ofFn fun i => freq pts (e i).val) := by
  obtain ⟨n,w,hn,sorted,pattern,hw⟩ := choose_weights pts h
  obtain ⟨p,hp,fp⟩ := lift_order (freq pts) (n+1) w (suppPts pts).val hw
  have inj : Function.Injective p := by
    apply List.nodup_ofFn.mp
    apply Multiset.coe_nodup.mp
    rw [hp]
    exact (suppPts pts).nodup
  have mem (x : Word 4) : x ∈ suppPts pts ↔ ∃ i, p i = x := by
    rw [← Finset.mem_val, ← hp, Multiset.mem_coe, List.mem_ofFn]
  let g (i : Fin (n+1)) : ↥(suppPts pts) := ⟨p i,(mem _).mpr ⟨i,rfl⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eq
      exact inj (congrArg Subtype.val eq)
    · intro x
      obtain ⟨i,hi⟩ := (mem x.val).mp x.property
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective g bij
  have weights : (fun i => freq pts (e i).val) = w := funext fp
  refine ⟨n,e,hn,?_,?_⟩
  · rw [weights]
    intro i j le
    exact sorted i j le
  · rw [weights]
    exact pattern

/-- Transport the entire eight-term sequence. This identity includes all
    points of multiplicity zero as well as the vertices. -/
theorem freq_inverse (pts : Fin 8 → Word 4) (A : Word 4 ≃ᵃ[F] Word 4) (y : Word 4) :
    freq (A ∘ pts) y = freq pts (A.symm y) := by
  unfold freq
  simp only [Function.comp_apply, A.apply_eq_iff_eq_symm_apply]

theorem sum_eight (pts : Fin 8 → Word 4) (L : Word 4 ≃ₗ[F] Word 4) (b : Word 4) :
    (∑ t, place L b (pts t)) = L (∑ t, pts t) := by
  have two : (2 : ℕ) • b = 0 := by
    rw [two_smul]
    funext k
    exact (by decide : ∀ x : F, x + x = 0) (b k)
  have eight : (8 : ℕ) • b = 0 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, mul_smul, two, smul_zero]
  simp only [place_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, eight, add_zero, map_sum]

private theorem exact_image (pts : Fin 8 → Word 4) {n : ℕ}
    (e : Fin (n+1) ≃ ↥(suppPts pts)) (A : Word 4 ≃ᵃ[F] Word 4)
    (send : ∀ i, A (e i).val = vertex i.val) :
    suppPts (A ∘ pts) = Finset.univ.image (fun i : Fin (n+1) => vertex i.val) := by
  have mem (x : Word 4) : x ∈ suppPts pts ↔ ∃ t, pts t = x := by simp [suppPts]
  ext y
  simp only [suppPts, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨t,rfl⟩
    let x : ↥(suppPts pts) := ⟨pts t,(mem _).mpr ⟨t,rfl⟩⟩
    refine ⟨e.symm x, ?_⟩
    rw [← send, e.apply_symm_apply] <;> rfl
  · rintro ⟨i,rfl⟩
    obtain ⟨t,ht⟩ := (mem _).mp (e i).property
    exact ⟨t,(congrArg A ht).trans (send i)⟩

/-- Both the ordering and the affine automorphism refer to the same pts.
    The image assertion rules out any further occupied label. -/
structure Placement (pts : Fin 8 → Word 4) where
  n : ℕ
  bound : n ≤ 4
  order : Fin (n+1) ≃ ↥(suppPts pts)
  L : Word 4 ≃ₗ[F] Word 4
  b : Word 4
  origin : b = -(L (order 0).val)
  send : ∀ i, place L b (order i).val = vertex i.val
  image_eq : suppPts (place L b ∘ pts) =
    Finset.univ.image (fun i : Fin (n+1) => vertex i.val)
  weights : ∀ i : Fin (n+1), freq (place L b ∘ pts) (vertex i.val) = freq pts (order i).val
  decreasing : Antitone (fun i : Fin (n+1) => freq (place L b ∘ pts) (vertex i.val))
  pattern : OrderedFive (List.ofFn fun i : Fin (n+1) => freq (place L b ∘ pts) (vertex i.val))

theorem place_support (pts : Fin 8 → Word 4) (facts : SupportFacts pts) :
    Nonempty (Placement pts) := by
  obtain ⟨n,e,hn,sorted,pattern⟩ := order_support pts facts.shapes
  let p (i : Fin (n+1)) := (e i).val
  have ind : AffineIndependent F p := facts.independent.comp_embedding e.toEmbedding
  obtain ⟨L,send⟩ := send_ordered hn p ind
  let b := -(L (p 0))
  have weights (i : Fin (n+1)) :
      freq (place L b ∘ pts) (vertex i.val) = freq pts (e i).val := by
    rw [freq_inverse, ← send i]
    exact congrArg (freq pts) ((place L b).symm_apply_apply (p i))
  have eq : (fun i : Fin (n+1) => freq (place L b ∘ pts) (vertex i.val)) =
      (fun i => freq pts (e i).val) := funext weights
  refine ⟨⟨n,hn,e,L,b,rfl,send,exact_image pts e (place L b) send,weights,?_,?_⟩⟩
  · rw [eq]
    exact sorted
  · rw [eq]
    exact pattern

variable {C : BinaryCode 73} {U : Submodule F C}

/-- Read a new point through the inverse affine map and the original
    16-label enumeration, without changing the physical f direction. -/
theorem original_count {pos : Position C U} {ch : Chart C U} {pts : Fin 8 → Word 4}
    (row : PhysicalRow pos ch pts) (P : Placement pts) (y : Word 4) :
    freq (place P.L P.b ∘ pts) y =
      mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y)) := by
  rw [freq_inverse, ← row.multiplicity]
  let x := (place P.L P.b).symm y
  change freq pts x = freq pts (Example50.enumSmall (Example50.enumSmall.symm x))
  rw [Equiv.apply_symm_apply]



theorem standard_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,_,_,_,facts⟩ := support_of_leaf cell pos leaf
  obtain ⟨P⟩ := place_support pts facts
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,original_count row P,sum_eight pts P.L P.b⟩

#check send_ordered
#check order_support
#check place_support
#check standard_of_leaf
#print axioms vertex_labels
#print axioms send_ordered
#print axioms order_support
#print axioms place_support
#print axioms original_count
#print axioms sum_eight
#print axioms standard_of_leaf

end
end Binary73.F4Std65

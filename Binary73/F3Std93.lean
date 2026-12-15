import Binary73.F3Support93
import Binary73.F4Sum66

namespace Binary73.F3Std93
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Rank62 F4Hits63 F3Support93
open F4Support64 (suppPts freq supportProfile)
open F4Std65 (place place_apply vertex vertex_labels send_ordered freq_inverse sum_eight)
open F4Sum66 (physical_sum chart_sum_v)
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

def Ordered (l : List ℕ) : Prop := l = [3,2,1,1,1]

private theorem choose_weights (pts : Fin 8 → Word 4) (h : Shape pts) :
    ∃ (n : ℕ) (w : Fin (n+1) → ℕ), n ≤ 4 ∧
      (∀ i j, i ≤ j → w j ≤ w i) ∧ Ordered (List.ofFn w) ∧
      supportProfile pts = (List.ofFn w : Multiset ℕ) := by
  exact ⟨4, ![3,2,1,1,1], by decide, by decide, rfl, h⟩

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
theorem order_support (pts : Fin 8 → Word 4) (h : Shape pts) :
    ∃ (n : ℕ) (e : Fin (n+1) ≃ ↥(suppPts pts)), n ≤ 4 ∧
      Antitone (fun i => freq pts (e i).val) ∧
      Ordered (List.ofFn fun i => freq pts (e i).val) := by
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
  pattern : Ordered (List.ofFn fun i : Fin (n+1) => freq (place L b ∘ pts) (vertex i.val))

theorem place_support (pts : Fin 8 → Word 4) (facts : ThreeFacts pts) :
    Nonempty (Placement pts) := by
  obtain ⟨n,e,hn,sorted,pattern⟩ := order_support pts facts.profile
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

variable {pos : Position C U} {ch : Chart C U} {pts : Fin 8 → Word 4}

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

structure EightSums (ch : Chart C U) (pts : Fin 8 → Word 4) (P : Placement pts) : Prop where
  original : (∑ t, pts t) = smallWord 1
  physical : ∀ sp : Spectrum C U, ch.a (∑ t, pts t) = sp.v
  standard : (∑ t, place P.L P.b (pts t)) = P.L (smallWord 1)
  label14 : P.L (smallWord 1) = smallWord 14

theorem sums_at_placement (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) (P : Placement pts) : EightSums ch pts P := by
  have h := standard_sum p fam row P
  have ord : profileList P = [3,2,1,1,1] := P.pattern
  refine ⟨physical_sum p fam row, chart_sum_v p fam row, h, ?_⟩
  rw [← h,group_occurrences P,ord]
  decide +kernel

theorem sums_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 3 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 3 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 3 ∧
        ThreeFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧ EightSums ch pts P := by
  obtain ⟨ch,fam,three,ne,nt,pts,row,h3,facts⟩ := support_of_leaf cell pos leaf
  obtain ⟨P⟩ := place_support pts facts
  exact ⟨ch,fam,three,ne,nt,pts,row,h3,facts,P,original_count row P,sum_eight pts P.L P.b,
    sums_at_placement (cell_iff.mp cell).1 fam row P⟩

#check order_support
#check place_support
#check original_count
#check sums_at_placement
#check sums_of_leaf
#print axioms order_support
#print axioms place_support
#print axioms original_count
#print axioms sums_at_placement
#print axioms sums_of_leaf

end
end Binary73.F3Std93

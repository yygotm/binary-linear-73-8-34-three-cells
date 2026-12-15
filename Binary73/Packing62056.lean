import Binary73.Pair62056
import Binary73.Leaf80054

namespace Binary73.Leaf62056
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 Coincident52
open Leaf80054 (shifted sixDirections six_size)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

theorem q_cancel (z f : Q) : z+f+f=z := Subtype.ext (cancel_shift z.val f.val)
theorem q_zero (z f : Q) : z+f=0 ↔ z=f := by
  constructor
  · intro h; exact Subtype.ext ((shift_zero z.val f.val).mp (congrArg Subtype.val h))
  · intro hz; subst z; exact Subtype.ext ((shift_zero f.val f.val).mpr rfl)
theorem q_self (z f : Q) : z+f=f ↔ z=0 := by
  constructor
  · intro h; exact add_right_cancel (h.trans (zero_add f).symm)
  · rintro rfl; exact zero_add _

theorem in_six (pos : Position C U) (z : pos.Q) :
    z∈sixDirections pos ↔ z∈D U pos.Q ∧ z≠0 ∧ z≠pos.f := by
  simp [sixDirections,not_or,and_assoc]
theorem partner_six (pos : Position C U) (z : pos.Q) :
    z+pos.f∈sixDirections pos ↔ z∈sixDirections pos := by
  have forward (t : pos.Q) (h : t∈sixDirections pos) : t+pos.f∈sixDirections pos := by
    obtain ⟨d,n,m⟩ := (in_six pos t).mp h
    exact (in_six pos _).mpr ⟨(D U pos.Q).add_mem d pos.fD,mt (q_zero t _).mp m,mt (q_self t _).mp n⟩
  exact ⟨fun h => q_cancel z pos.f ▸ forward (z+pos.f) h,forward z⟩

theorem packing_exists (cell : Intrinsic.Cell C U 34) (pos : Position C U) : Nonempty (RowPacking pos) := by
  obtain ⟨j,hj⟩ := pivot_exists pos.f.val (fun h => pos.fn (Subtype.ext h))
  let side (z : pos.Q) : Prop := z.val.val j=pos.e.val.val j
  let S := sixDirections pos
  let L := S.filter side
  have flip (z : pos.Q) : side (z+pos.f) ↔ ¬ side z :=
    (by decide : ∀ x b t : F,b≠0 → (x+b=t ↔ x≠t)) _ _ _ hj
  let w (z : pos.Q) : ℤ := if z∈S then 1 else 0
  have invariant (z : pos.Q) : w (z+pos.f)=w z := by simp only [w,S,partner_six]
  have halves := sum_halves (Equiv.addRight pos.f) side w flip invariant
  have sw : (∑ z,w z)=(S.card:ℤ) := by simp [w,Finset.sum_boole]
  have sl : (∑ z : pos.Q,if side z then w z else 0)=(L.card:ℤ) := by
    have eq (z : pos.Q) : (if side z then w z else 0) = (if z∈L then (1:ℤ) else 0) := by
      by_cases a : side z <;> by_cases b : z∈S <;> simp [L,w,a,b]
    simp [eq,Finset.sum_boole]
  rw [sw,sl] at halves
  have six : S.card=6 := six_size (pos:=pos) cell
  have en : pos.e≠0 := by intro eq; have h := pos.eight; rw [eq] at h; simp [outer] at h
  refine ⟨⟨L,by omega,Finset.mem_filter.mpr ⟨(in_six pos _).mpr ⟨pos.eD,en,pos.ne⟩,rfl⟩,?_,?_⟩⟩
  · intro z hz; exact (in_six pos z).mp (Finset.mem_filter.mp hz).1
  · intro z hz hnext
    exact (flip z).mp (Finset.mem_filter.mp hnext).2 (Finset.mem_filter.mp hz).2

def point (ch : Chart C U) (z : Q) (j : Label) : C := z.val+(param ch.a j).val
def rowSum (ch : Chart C U) (z : Q) (c : C) : ℤ := ∑ j : Label,pairTerm c (point ch z j)

theorem point_shift {pos : Position C U} (ch : Chart C U) (a : Label) (z : pos.Q) (j : Label) :
    point ch z j+shifted pos ch a=point ch (z+pos.f) (j^^^a) := by
  unfold point shifted; rw [chart_xor]
  change _=(z.val+pos.f.val)+((param ch.a j).val+(param ch.a a).val)
  abel

def pointsEquiv (pos : Position C U) (ch : Chart C U) : pos.Q × Label ≃ C := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=F) (M:=C) pos.Q
  exact (Equiv.prodComm pos.Q Label).trans
    (((param ch.a).prodCongr (Equiv.refl pos.Q)).trans (U.prodEquivOfIsCompl pos.Q pos.comp).toEquiv)

theorem chart_point (pos : Position C U) (ch : Chart C U) (z : pos.Q) (j : Label) :
    pointsEquiv pos ch (z,j)=point ch z j := by
  change (param ch.a j).val+z.val=z.val+(param ch.a j).val; exact add_comm _ _

/-- Distinct selected rows and labels yield distinct unordered pairs:
    the only possible collision has the same starting point. Both ends are
    nonzero, hence the exceptional pair is absent. -/
theorem physical_packing {pos : Position C U} (ch : Chart C U) (a : Label) (b : RowPacking pos) :
    (∀ z∈b.leaders,∀ j : Label,
      point ch z j≠0 ∧ point ch z j+shifted pos ch a≠0) ∧
    (∀ z∈b.leaders,∀ y∈b.leaders,∀ j l : Label,
      (point ch z j=point ch y l ∨ point ch z j=point ch y l+shifted pos ch a) →
      z=y ∧ j=l) := by
  constructor
  · intro z hz j
    obtain ⟨_,zn,zf⟩ := b.regular z hz
    constructor
    · intro h; exact nonzero_shift pos.comp z zn _ (congrArg Subtype.val h)
    · rw [point_shift]; intro h
      exact nonzero_shift pos.comp (z+pos.f) (mt (q_zero z _).mp zf) _ (congrArg Subtype.val h)
  · intro z hz y hy j l h
    have inj (v u : pos.Q) (i t : Label) (eq : point ch v i=point ch u t) :
        (v,i)=(u,t) := (pointsEquiv pos ch).injective (by simpa only [chart_point] using eq)
    rcases h with h|h
    · exact Prod.mk.inj (inj _ _ _ _ h)
    · rw [point_shift] at h
      have zy := (Prod.mk.inj (inj _ _ _ _ h)).1
      exact False.elim (b.separate y hy (zy ▸ hz))

theorem partner_row {pos : Position C U} (ch : Chart C U) (a : Label) (z : pos.Q) :
    rowSum ch (z+pos.f) (shifted pos ch a) = rowSum ch z (shifted pos ch a) := by
  let c := shifted pos ch a
  let V (j : Label) := pairTerm c (point ch (z+pos.f) j)
  change (∑ j,V j)=_
  rw [←(xorShift a).sum_comp V]
  apply Finset.sum_congr rfl
  intro j _
  change pairTerm c (point ch (z+pos.f) (j^^^a))=pairTerm c (point ch z j)
  rw [←point_shift]; exact term_swap c _

/-- Add both orientations of the selected cosets, then divide exactly by two. -/
theorem packing_le_pi {pos : Position C U} (ch : Chart C U) (a : Label) (b : RowPacking pos) :
    (∑ z∈b.leaders,rowSum ch z (shifted pos ch a)) ≤ pairPi (shifted pos ch a) := by
  let c := shifted pos ch a
  let R (z : pos.Q) := rowSum ch z c
  let S (z : pos.Q) : ℤ := if z∈b.leaders then R z else 0
  have positive (z : pos.Q) : 0≤R z := Finset.sum_nonneg (fun j _ => term_nonneg c _)
  have each (z : pos.Q) : S z+S (z+pos.f) ≤ R z := by
    have eq : R (z+pos.f)=R z := partner_row ch a z
    by_cases sel : z∈b.leaders
    · simp [S,sel,b.separate z sel]
    · by_cases other : z+pos.f∈b.leaders <;> simp [S,sel,other,eq,positive]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => each z)
  rw [Finset.sum_add_distrib,show (∑ z : pos.Q,S (z+pos.f))=∑ z,S z from
    Equiv.sum_comp (Equiv.addRight pos.f) S] at h
  have sel : (∑ z : pos.Q,S z)=∑ z∈b.leaders,R z := Finset.sum_ite_mem_eq b.leaders R
  rw [sel] at h
  have total : (∑ z : pos.Q,R z)=∑ x : C,pairTerm c x := by
    rw [←(pointsEquiv pos ch).sum_comp (pairTerm c),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro j _; rw [chart_point]
  have cn : c≠0 := fun eq => nonzero_shift pos.comp pos.f pos.fn _ (congrArg Subtype.val eq)
  rw [total,←twice_pi c cn] at h
  change (∑ z∈b.leaders,R z) ≤ pairPi c
  omega

end
end Binary73.Leaf62056

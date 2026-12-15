import Binary73.F4Phase70
import Binary73.Phases52

namespace Binary73.F4Point71
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70
open Coincident52 (point point_apply quintet_parity)
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {C : BinaryCode 73} {U Q : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}

/-- One functional per physical quintet, before any choice of direction. -/
def pointD (fam : Family pos ch) (i : Fin 8) : Module.Dual F (D U pos.Q) :=
  (point (Q := pos.Q) (fam.sites i)).comp (D U pos.Q).subtype

theorem pointD_apply (fam : Family pos ch) (i : Fin 8) (z : D U pos.Q) :
    pointD fam i z = ∑ j, values (fam.sites i) z.val j :=
  point_apply (fam.sites i) z.val

def fDir (pos : Position C U) : D U pos.Q := ⟨pos.f,pos.fD⟩
def eDir (pos : Position C U) : D U pos.Q := ⟨pos.e,pos.eD⟩

def fFactor (k : Kind) : ℤ := if k = .F then -3 else 1

def eFactor : Kind → ℤ
  | .F => 1
  | .E => -3
  | .T => 5

private theorem regular_sign (s : Sites) (z : Q)
    (nn : ¬normal s z) (nm : ¬minority s z) :
    score s z = sign (point s z) := by
  obtain ⟨ls,n,m⟩ := five_scores (values s z)
  have no5 := n.not.mp nn
  have no3 := m.not.mp nm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ls
  rw [score, point_apply]
  apply (quintet_parity (values s z)).1
  omega

private theorem minor_sign (s : Sites) (z : Q) (hm : minority s z) :
    score s z = -3 * sign (point s z) := by
  rw [point_apply]
  exact (quintet_parity (values s z)).2.1 ((five_scores (values s z)).2.2.mp hm)

private theorem normal_sign (s : Sites) (z : Q) (hn : normal s z) :
    score s z = 5 * sign (point s z) := by
  rw [point_apply]
  exact (quintet_parity (values s z)).2.2 ((five_scores (values s z)).2.1.mp hn)

private theorem e_nonzero (pos : Position C U) : pos.e ≠ 0 := by
  intro eq
  have h := pos.eight
  rw [eq] at h
  simp [outer] at h

theorem f_score (p : Parent C U) (fam : Family pos ch) (i : Fin 8) :
    score (fam.sites i) pos.f = fFactor (fam.tag i) * sign (pointD fam i (fDir pos)) := by
  have mt := minority_tag pos ch fam i
  by_cases hf : fam.tag i = .F
  · rw [fFactor, if_pos hf]
    exact minor_sign _ _ (mt.mpr hf)
  · have bound := (physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)).normals pos.f
    have nn : ¬normal (fam.sites i) pos.f :=
      fun hn => (bound hn).elim pos.fn (Ne.symm pos.ne)
    rw [fFactor, if_neg hf, one_mul]
    exact regular_sign _ _ nn (mt.not.mpr hf)

theorem e_score (fam : Family pos ch) (i : Fin 8) :
    score (fam.sites i) pos.e = eFactor (fam.tag i) * sign (pointD fam i (eDir pos)) := by
  cases tag : fam.tag i with
  | F =>
    have hf : Fclass (fam.sites i) pos.f := (fam.exactClass i .F).mpr tag
    have nn : ¬normal (fam.sites i) pos.e := fun n => e_nonzero pos (hf.1 pos.e n)
    have nm : ¬minority (fam.sites i) pos.e := by
      intro m
      have he := (fam.exactClass i .E).mp ⟨hf.1,m⟩
      rw [tag] at he
      cases he
    simp only [eFactor,one_mul]
    exact regular_sign _ _ nn nm
  | E =>
    have he : Eclass (fam.sites i) pos.e := (fam.exactClass i .E).mpr tag
    exact minor_sign _ _ he.2
  | T =>
    have ht : Tclass (fam.sites i) pos.e U := (fam.exactClass i .T).mpr tag
    exact normal_sign _ _ ((ht.1 pos.e).mpr (Or.inr rfl))

/-- Every other nonzero direction in D reads this same point with factor 1. -/
theorem ordinary_score (p : Parent C U) (fam : Family pos ch) (i : Fin 8)
    (z : D U pos.Q) (nz : z.val ≠ 0) (ne : z.val ≠ pos.e) (nf : z.val ≠ pos.f) :
    score (fam.sites i) z.val = sign (pointD fam i z) := by
  have b := physical_bounds p ch pos _ (odd_one ch i) _ (fam.blocks i)
  exact regular_sign (fam.sites i) z.val
    (fun n => (b.normals z.val n).elim nz ne)
    (fun m => (b.minorities z.val z.property m).elim ne nf)


theorem g_score (p : Parent C U) (fam : Family pos ch) (i : Fin 8) :
    score (fam.sites i) (pos.e + pos.f) =
      sign (pointD fam i (fDir pos) + pointD fam i (eDir pos)) := by
  have nz : pos.e + pos.f ≠ 0 := fun eq => pos.ne (Subtype.ext (Subtype.ext
    ((add_eq_zero_iff_eq _ _).mp (congrArg (fun x : pos.Q => x.val.val) eq))))
  have ne : pos.e + pos.f ≠ pos.e := fun eq =>
    pos.fn (add_left_cancel (eq.trans (add_zero pos.e).symm))
  have nf : pos.e + pos.f ≠ pos.f := fun eq =>
    e_nonzero pos (add_right_cancel (eq.trans (zero_add pos.f).symm))
  have g := ordinary_score p fam i
    ⟨pos.e + pos.f, (D U pos.Q).add_mem pos.eD pos.fD⟩ nz ne nf
  change score (fam.sites i) (pos.e + pos.f) =
    sign (point (fam.sites i) (pos.e + pos.f)) at g
  rw [map_add, add_comm (point (fam.sites i) pos.e) (point (fam.sites i) pos.f)] at g
  exact g

/-- A single table, including its physical parity witness for every z. -/
structure SignTable (fam : Family pos ch) (i : Fin 8) : Prop where
  parity : ∀ z : D U pos.Q, pointD fam i z = ∑ j, values (fam.sites i) z.val j
  fRow : score (fam.sites i) pos.f = fFactor (fam.tag i) * sign (pointD fam i (fDir pos))
  eRow : score (fam.sites i) pos.e = eFactor (fam.tag i) * sign (pointD fam i (eDir pos))
  ordinary : ∀ z : D U pos.Q, z.val ≠ 0 → z.val ≠ pos.e → z.val ≠ pos.f →
    score (fam.sites i) z.val = sign (pointD fam i z)
  gRow : score (fam.sites i) (pos.e + pos.f) =
    sign (pointD fam i (fDir pos) + pointD fam i (eDir pos))

theorem sign_table (p : Parent C U) (fam : Family pos ch) (i : Fin 8) :
    SignTable fam i :=
  ⟨pointD_apply fam i, f_score p fam i, e_score fam i,
    ordinary_score p fam i, g_score p fam i⟩

/-- Use the old index i for both the translation and the five sites. -/
theorem point_sign {fam : Family pos ch} {P : Placement pts} {t i : Fin 8}
    (ph : PhaseAt fam P v h o M t i) (tab : SignTable fam i) :
    pointSign (candidate (profileList P) v h o) t =
      correction (back P M o) i * sign (pointD fam i (fDir pos)) := by
  by_cases hf : fam.tag i = .F
  · rw [ph.pointF hf, tab.fRow, fFactor, if_pos hf]
    have div3 : ∀ x : F, (-(-3 * sign x)) / 3 = sign x := by decide +kernel
    rw [div3]
  · rw [ph.pointOther hf, tab.fRow, fFactor, if_neg hf, one_mul]

structure PointAt (fam : Family pos ch) (P : Placement pts)
    (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4) (t i : Fin 8) : Prop where
  phase : PhaseAt fam P v h o M t i
  table : SignTable fam i
  corrected : pointSign (candidate (profileList P) v h o) t =
    correction (back P M o) i * sign (pointD fam i (fDir pos))

/-- Extend the *given* permutation pointwise. No new matching or gauge. -/
theorem points_at (p : Parent C U) (fam : Family pos ch) (P : Placement pts)
    (newToOld : Fin 8 ≃ Fin 8)
    (ph : ∀ t, PhaseAt fam P v h o M t (newToOld t)) :
    ∀ t, PointAt fam P v h o M t (newToOld t) := by
  intro t
  have tab := sign_table p fam (newToOld t)
  exact ⟨ph t, tab, point_sign (ph t) tab⟩

def WithPoints (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ newToOld : Fin 8 ≃ Fin 8, ∀ t, PointAt fam P v h o M t (newToOld t)

theorem points_of_phased (p : Parent C U) (fam : Family pos ch)
    (P : Placement pts) (phased : Phased fam P) : WithPoints fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,idx,ph⟩ :=
    phased
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,idx,
    points_at p fam P idx ph⟩

theorem points_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithPoints fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,phased⟩ :=
    phases_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    points_of_phased (cell_iff.mp cell).1 fam P phased⟩

#check pointD_apply
#check f_score
#check e_score
#check ordinary_score
#check g_score
#check sign_table
#check point_sign
#check points_at
#check points_of_phased
#check points_of_leaf
#print axioms pointD_apply
#print axioms f_score
#print axioms e_score
#print axioms ordinary_score
#print axioms g_score
#print axioms sign_table
#print axioms point_sign
#print axioms points_at
#print axioms points_of_phased
#print axioms points_of_leaf

end
end Binary73.F4Point71

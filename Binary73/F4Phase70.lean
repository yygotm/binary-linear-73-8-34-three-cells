import Binary73.F4Rows69

namespace Binary73.F4Phase70
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}

/-- t indexes the new row, i indexes the original physical quintet.
    G sends new points to old points. The dual relation uses the inverse
    of its linear part, with no translation in this definition. -/
def DualMatch (G : Word 4 ≃ᵃ[F] Word 4) (t i : Fin 8) : Prop :=
  lin (oddLabel i) = (lin (oddLabel t)).comp G.linear.symm.toLinearMap

theorem dual_read {G : Word 4 ≃ᵃ[F] Word 4} {t i : Fin 8}
    (d : DualMatch G t i) (x : Word 4) :
    lin (oddLabel i) (G.linear x) = lin (oddLabel t) x := by
  unfold DualMatch at d
  rw [d]
  change lin (oddLabel t) (G.linear.symm (G.linear x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem odd_equiv (G : Word 4 ≃ᵃ[F] Word 4)
    (fixes : G.linear (smallWord 1) = smallWord 1) :
    ∃ newToOld : Fin 8 ≃ Fin 8, ∀ t, DualMatch G t (newToOld t) := by
  have existsOld (t : Fin 8) : ∃ i : Fin 8, DualMatch G t i := by
    obtain ⟨m,hm⟩ := dualEnum.surjective ((lin (oddLabel t)).comp G.linear.symm.toLinearMap)
    change lin m = (lin (oddLabel t)).comp G.linear.symm.toLinearMap at hm
    have ev : lin m (G.linear (smallWord 1)) = lin (oddLabel t) (smallWord 1) := by
      rw [hm]
      change lin (oddLabel t) (G.linear.symm (G.linear (smallWord 1))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [fixes, lin_dot, lin_dot] at ev
    have oddM : bit m 1 = 1 :=
      ev.trans ((by decide +kernel : ∀ t : Fin 8, bit (oddLabel t) 1 = 1) t)
    obtain ⟨i,hi⟩ := (by decide +kernel :
      ∀ l : Label, bit l 1 = 1 → ∃ j : Fin 8, l = oddLabel j) m oddM
    rw [hi] at hm
    exact ⟨i,hm⟩
  choose f hf using existsOld
  have inj : Function.Injective f := by
    intro t u eq
    have el : lin (oddLabel t) = lin (oddLabel u) := by
      apply LinearMap.ext
      intro x
      rw [← dual_read (hf t) x, ← dual_read (hf u) x, eq]
    have e : oddLabel t = oddLabel u := dualEnum.injective el
    exact (by decide +kernel : ∀ j k : Fin 8, oddLabel j = oddLabel k → j = k) t u e
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

def labelsBack (G : Word 4 ≃ᵃ[F] Word 4) : Label ≃ Label :=
  (Example50.enumSmall.trans G.toEquiv).trans Example50.enumSmall.symm

theorem labelsBack_word (G : Word 4 ≃ᵃ[F] Word 4) (j : Label) :
    smallWord (labelsBack G j) = G (smallWord j) := by
  change Example50.enumSmall (Example50.enumSmall.symm (G (smallWord j))) = _
  rw [Equiv.apply_symm_apply]

/-- The translation is in the OLD chart, evaluated by the OLD odd label. -/
def correction (G : Word 4 ≃ᵃ[F] Word 4) (i : Fin 8) : ℤ :=
  sign (lin (oddLabel i) (G 0))

theorem character_back {G : Word 4 ≃ᵃ[F] Word 4} {t i : Fin 8}
    (d : DualMatch G t i) (j : Label) :
    sign (bit (oddLabel t) j) =
      correction G i * sign (bit (oddLabel i) (labelsBack G j)) := by
  have aff (x : Word 4) : G x = G.linear x + G 0 := by
    have e := G.map_vadd (0 : Word 4) x
    change G (x + 0) = G.linear x + G 0 at e
    rw [add_zero] at e
    exact e
  have ev : bit (oddLabel i) (labelsBack G j) =
      bit (oddLabel t) j + lin (oddLabel i) (G 0) := by
    unfold bit
    rw [← lin_dot, ← lin_dot, labelsBack_word, aff (smallWord j), map_add, dual_read d]
  rw [ev, sign_add]
  exact (by decide +kernel : ∀ x y : F, sign x = sign y * (sign x * sign y))
    (bit (oddLabel t) j) (lin (oddLabel i) (G 0))

theorem signed_transport {G : Word 4 ≃ᵃ[F] Word 4} {t i : Fin 8}
    (d : DualMatch G t i) (k : Label → ℤ) :
    hat (fun j => k (labelsBack G j)) (oddLabel t) =
      correction G i * hat k (oddLabel i) := by
  unfold hat
  rw [← (labelsBack G).sum_comp (fun j => k j * sign (bit (oddLabel i) j)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [character_back d j]
  ring

theorem candidate_hat (P : Placement pts) (mt : Matches pos ch P v h o M)
    {t i : Fin 8} (d : DualMatch (back P M o) t i) :
    oddCoeff (candidate (profileList P) v h o) t =
      correction (back P M o) i * hat (mass ch pos.f.val) (oddLabel i) := by
  have coeffs :
      (fun j : Label => Int.ofNat (((candidate (profileList P) v h o)[j.val]?).getD 0)) =
        (fun j => mass ch pos.f.val (labelsBack (back P M o) j)) := by
    funext j
    rw [mt.component j] <;> rfl
  rw [oddCoeff, coeffs]
  exact signed_transport d (mass ch pos.f.val)


def pointValue (z : ℤ) : ℤ := if z.natAbs = 6 then z / 6 else (-z) / 2

def pointSign (r : List ℕ) (t : Fin 8) : ℤ := pointValue (oddCoeff r t)

/-- The only score cases are those of five signs. PhaseBounds excludes
    the two constant quintets. Division is exact in the selected branch. -/
private theorem point_rule (z c s : ℤ) (eq : z = c * (-2 * s))
    (hc : c = 1 ∨ c = -1) (hs : s ∈ ([-5,-3,-1,1,3,5] : List ℤ))
    (hb : z.natAbs = 2 ∨ z.natAbs = 6) :
    (z.natAbs = 6 ↔ s = 3 ∨ s = -3) ∧
    (z.natAbs = 6 → pointValue z = c * ((-s) / 3)) ∧
    (z.natAbs ≠ 6 → pointValue z = c * s) ∧
    (pointValue z = 1 ∨ pointValue z = -1) := by
  subst z
  revert hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;> decide +kernel

/-- All equalities refer to the very same candidate and physical quintet.
    The last two cases compute signs, not the identity of a special point. -/
structure PhaseAt (fam : Family pos ch) (P : Placement pts)
    (v h o : Label) (M : Word 4 ≃ₗ[F] Word 4) (t i : Fin 8) : Prop where
  dual : DualMatch (back P M o) t i
  physical : oddCoeff (candidate (profileList P) v h o) t =
    correction (back P M o) i * hat (mass ch pos.f.val) (oddLabel i)
  occurrences : oddCoeff (candidate (profileList P) v h o) t =
    correction (back P M o) i * signedPts pts (oddLabel i)
  sites : oddCoeff (candidate (profileList P) v h o) t =
    correction (back P M o) i * (-2 * score (fam.sites i) pos.f)
  strong : (oddCoeff (candidate (profileList P) v h o) t).natAbs = 6 ↔ fam.tag i = .F
  pointF : fam.tag i = .F → pointSign (candidate (profileList P) v h o) t =
    correction (back P M o) i * ((-score (fam.sites i) pos.f) / 3)
  pointOther : fam.tag i ≠ .F → pointSign (candidate (profileList P) v h o) t =
    correction (back P M o) i * score (fam.sites i) pos.f
  unitSign : pointSign (candidate (profileList P) v h o) t = 1 ∨
    pointSign (candidate (profileList P) v h o) t = -1

theorem phase_at (p : Parent C U) (fam : Family pos ch) (row : PhysicalRow pos ch pts)
    (P : Placement pts) (mt : Matches pos ch P v h o M)
    {t i : Fin 8} (d : DualMatch (back P M o) t i) :
    PhaseAt fam P v h o M t i := by
  have out := ordinary_outer p ch pos.comp pos.e pos.eight pos.f pos.fn (Ne.symm pos.ne)
  have old := (ordinary_D_row p ch pos.comp pos.aligned pos.f pos.fn pos.fD out
    fam.sites fam.blocks).1 i
  have physical := candidate_hat P mt d
  have occ : oddCoeff (candidate (profileList P) v h o) t =
      correction (back P M o) i * signedPts pts (oddLabel i) := by
    rw [row.spectrum]
    exact physical
  have sites : oddCoeff (candidate (profileList P) v h o) t =
      correction (back P M o) i * (-2 * score (fam.sites i) pos.f) := by
    rw [occ, row.spectrum, old]
  have hc : correction (back P M o) i = 1 ∨ correction (back P M o) i = -1 :=
    (by decide +kernel : ∀ x : F, sign x = 1 ∨ sign x = -1)
      (lin (oddLabel i) (back P M o 0))
  have scores := five_scores (values (fam.sites i) pos.f)
  have tag : fam.tag i = .F ↔ score (fam.sites i) pos.f = 3 ∨
      score (fam.sites i) pos.f = -3 :=
    (minority_tag pos ch fam i).symm.trans scores.2.2
  obtain ⟨size,big,small,unit⟩ := point_rule _ _ _ sites hc scores.1
    ((f_phases_bounds _ mt.generated).2.1 t)
  have strong := size.trans tag.symm
  exact ⟨d, physical, occ, sites, strong, fun hf => big (strong.mpr hf),
    fun hn => small (fun he => hn (strong.mp he)), unit⟩

/-- One permutation, simultaneously for all eight signs, for the supplied
    placement, bridge and matches. -/
theorem phases_at (p : Parent C U) (fam : Family pos ch) (row : PhysicalRow pos ch pts)
    (P : Placement pts) (br : Bridge pos ch P v h o M) (mt : Matches pos ch P v h o M) :
    ∃ newToOld : Fin 8 ≃ Fin 8, ∀ t, PhaseAt fam P v h o M t (newToOld t) := by
  obtain ⟨idx,hd⟩ := odd_equiv (back P M o) br.fixes
  exact ⟨idx,fun t => phase_at p fam row P mt (hd t)⟩

/-- The prefix is exactly Listed. The phase conclusions sit under its
    quantifiers, so no second choice of P, h, o or M is involved. -/
def Phased (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ newToOld : Fin 8 ≃ Fin 8, ∀ t, PhaseAt fam P v h o M t (newToOld t)

theorem phases_of_listed (p : Parent C U) (fam : Family pos ch)
    (row : PhysicalRow pos ch pts) (P : Placement pts)
    (listed : Listed pos ch P) : Phased fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt⟩ :=
    listed
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    phases_at p fam row P br mt⟩

theorem phases_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ Phased fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,listed⟩ :=
    rows_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    phases_of_listed (cell_iff.mp cell).1 fam row P listed⟩

#check dual_read
#check odd_equiv
#check labelsBack_word
#check character_back
#check signed_transport
#check candidate_hat
#check phase_at
#check phases_at
#check phases_of_listed
#check phases_of_leaf
#print axioms dual_read
#print axioms odd_equiv
#print axioms labelsBack_word
#print axioms character_back
#print axioms signed_transport
#print axioms candidate_hat
#print axioms phase_at
#print axioms phases_at
#print axioms phases_of_listed
#print axioms phases_of_leaf

end
end Binary73.F4Phase70

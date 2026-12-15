import Binary73.F4Point71

namespace Binary73.F4Transport72
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {C : BinaryCode 73} {U Q : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}

/-- These two functions are used only for nonzero directions. -/
def targetMass (pos : Position C U) (z : D U pos.Q) : ℤ :=
  if z.val = pos.f then 8 else if z.val = pos.e then 20 else 4

def factor (pos : Position C U) (k : Kind) (z : D U pos.Q) : ℤ :=
  if z.val = pos.f then fFactor k else if z.val = pos.e then eFactor k else 1

/-- Both projections of the same physical row equation, at phase zero.
    In particular the odd coefficient formula also applies at e. -/
theorem old_laws (p : Parent C U) (fam : Family pos ch)
    (z : D U pos.Q) (nz : z.val ≠ 0) (i : Fin 8) :
    (∑ j, mass ch z.val.val j) = targetMass pos z ∧
    hat (mass ch z.val.val) (oddLabel i) = -2 * score (fam.sites i) z.val := by
  have od := (odd_reads_label ch i 1).symm.trans (odd_one ch i)
  obtain ⟨total,coeff⟩ := row_equations p ch pos.comp z.val nz 0
    (zero_phase p ch pos z.val z.property) (odd ch.a i) (oddLabel i)
    (odd_reads_label ch i) od
  obtain ⟨a0,a1,h0,h1⟩ := alpha_zero _ od
  rw [block_sum_sites _ _ (fam.blocks i) z.val] at coeff
  change Ahat (qbit z.val.val.val) 0 (oddLabel i) +
    2 * hat (mass ch z.val.val) (oddLabel i) = -4 * score (fam.sites i) z.val at coeff
  constructor
  · by_cases hf : z.val = pos.f
    · have q : qbit z.val.val.val = 0 :=
        (qzero p z.val.val).mpr ((pos.zeroSet z.val z.property).mpr (Or.inr hf))
      have ne : z.val ≠ pos.e := fun he => pos.ne (he.symm.trans hf)
      rw [q, a0, ordinary_outer p ch pos.comp pos.e pos.eight z.val nz ne] at total
      rw [targetMass, if_pos hf]
      omega
    · have q : qbit z.val.val.val = 1 :=
        (by decide : ∀ x : F, x ≠ 0 → x = 1) _ (fun eq =>
          ((pos.zeroSet z.val z.property).mp ((qzero p z.val.val).mp eq)).elim nz hf)
      rw [q, a1] at total
      rw [targetMass, if_neg hf]
      by_cases he : z.val = pos.e
      · have out : outer U z.val.val = 8 := by rw [he]; exact pos.eight
        rw [out] at total
        rw [if_pos he]
        omega
      · rw [ordinary_outer p ch pos.comp pos.e pos.eight z.val nz he] at total
        rw [if_neg he]
        omega
  · rcases (by decide : ∀ x : F, x = 0 ∨ x = 1) (qbit z.val.val.val) with q | q
    · rw [q, h0] at coeff
      omega
    · rw [q, h1] at coeff
      omega

theorem score_factor {fam : Family pos ch} {i : Fin 8} (tab : SignTable fam i)
    (z : D U pos.Q) (nz : z.val ≠ 0) :
    score (fam.sites i) z.val = factor pos (fam.tag i) z * sign (pointD fam i z) := by
  by_cases hf : z.val = pos.f
  · rw [factor, if_pos hf, show z = fDir pos from Subtype.ext hf]
    exact tab.fRow
  · rw [factor, if_neg hf]
    by_cases he : z.val = pos.e
    · rw [if_pos he, show z = eDir pos from Subtype.ext he]
      exact tab.eRow
    · rw [if_neg he, one_mul]
      exact tab.ordinary z nz he hf

/-- Choose a D basis just once. Its first two vectors are f and e.
    The third basis vector is not prescribed. -/
theorem direction_basis (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    (Finset.univ.erase (0 : D U pos.Q)).card = 7 ∧
    ∃ b : Word 3 ≃ₗ[F] D U pos.Q, b (bits 1) = fDir pos ∧ b (bits 2) = eDir pos := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup pos.Q := Submodule.addCommGroup (R:=F) (M:=C) pos.Q
  letI : AddCommGroup ↥(D U pos.Q) := Submodule.addCommGroup (R:=F) (M:=pos.Q) (D U pos.Q)
  have en : pos.e ≠ 0 := by intro he; have eq := pos.eight; rw [he] at eq; simp [outer] at eq
  have dd := (dim_D (cell_iff.mp cell).1 pos.comp).2
  have so := cell.sOne
  have rankD : Module.finrank F (D U pos.Q) = 3 := by omega
  have dc : Fintype.card (D U pos.Q) = 8 := by
    rw [Module.card_eq_pow_finrank (K:=F),rankD]; decide
  constructor
  · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : D U pos.Q)), Finset.card_univ, dc]
  obtain ⟨u,li,uf,ue⟩ := threeChart (fDir pos) (eDir pos)
    (fun h => pos.fn (congrArg Subtype.val h))
    (fun h => en (congrArg Subtype.val h))
    (fun h => pos.ne (congrArg Subtype.val h)) (by omega)
  have sur := (span_range_eq_top_iff_surjective_fintypeLinearCombination (R:=F) (v:=u)).mp
    (li.span_eq_top_of_card_eq_finrank' (by simpa using rankD.symm))
  let b := LinearEquiv.ofBijective (Fintype.linearCombination F u)
    ⟨li.fintypeLinearCombination_injective,sur⟩
  refine ⟨b,?_,?_⟩
  · change (Fintype.linearCombination F u) (bits 1) = fDir pos
    rw [show (bits 1 : Word 3) = Pi.single 0 1 by decide,
      Fintype.linearCombination_apply_single, one_smul, uf]
  · change (Fintype.linearCombination F u) (bits 2) = eDir pos
    rw [show (bits 2 : Word 3) = Pi.single 1 1 by decide,
      Fintype.linearCombination_apply_single, one_smul, ue]

/-- The image is contained in {0,G(0)}. This also works when G(0)=0. -/
theorem shift_exists (p : Parent C U) (ch : Chart C U) (pos : Position C U)
    (G : Word 4 ≃ᵃ[F] Word 4) (origin : G 0 ∈ oldK ch)
    (b : Word 3 ≃ₗ[F] D U pos.Q) (bf : b (bits 1) = fDir pos)
    (be : b (bits 2) = eDir pos) :
    ∃ ρ : D U pos.Q →ₗ[F] Word 4,
      ρ (fDir pos) = G 0 ∧ ρ (eDir pos) = 0 ∧ ρ (b (bits 4)) = 0 ∧
      ∀ z, ρ z ∈ oldK ch := by
  let proj : Module.Dual F (Word 3) := LinearMap.proj 0
  let l : Module.Dual F (D U pos.Q) := proj.comp b.symm.toLinearMap
  have readL (x : Word 3) : l (b x) = x 0 := by
    change (b.symm (b x)) 0 = x 0
    rw [LinearEquiv.symm_apply_apply]
  have zero : (0 : Word 4) ∈ oldK ch := by
    rw [oldK, chartK_eq p ch]
    exact Finset.mem_image.mpr ⟨0, by simp, by decide⟩
  refine ⟨l.smulRight (G 0),?_,?_,?_,?_⟩
  · rw [← bf, LinearMap.smulRight_apply, readL,
      show (bits 1 : Word 3) 0 = 1 by decide, one_smul]
  · rw [← be, LinearMap.smulRight_apply, readL,
      show (bits 2 : Word 3) 0 = 0 by decide, zero_smul]
  · rw [LinearMap.smulRight_apply, readL,
      show (bits 4 : Word 3) 0 = 0 by decide, zero_smul]
  · intro z
    rw [LinearMap.smulRight_apply]
    rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) (l z) with h | h
    · rw [h,zero_smul]; exact zero
    · rw [h,one_smul]; exact origin

/-- G sends the new f coordinates to the original chart. All rows
    have linear part G.linear, and only their origins depend on z. -/
def rowMap (G : Word 4 ≃ᵃ[F] Word 4) (r : Word 4) : Word 4 ≃ᵃ[F] Word 4 :=
  place G.linear r

theorem rowMap_apply (G : Word 4 ≃ᵃ[F] Word 4) (r x : Word 4) :
    rowMap G r x = G.linear x + r := place_apply G.linear r x

theorem rowMap_f (G : Word 4 ≃ᵃ[F] Word 4) :
    rowMap G (G 0) = G := by
  apply AffineEquiv.ext
  intro x
  have h := G.map_vadd (0 : Word 4) x
  change G (x + 0) = G.linear x + G 0 at h
  rw [add_zero] at h
  exact (rowMap_apply G (G 0) x).trans h.symm

def readNat (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (ρ : D U Q →ₗ[F] Word 4) (z : D U Q) (j : Label) : ℕ :=
  mult ch z.val.val (labelsBack (rowMap G (ρ z)) j)

def readRow (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (ρ : D U Q →ₗ[F] Word 4) (z : D U Q) (j : Label) : ℤ :=
  (readNat ch G ρ z j : ℤ)

/-- The point is indexed by the new t. Both summands use the same old i.
    The result is a linear functional on D, not a separately chosen sign. -/
def newPoint (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (ρ : D U pos.Q →ₗ[F] Word 4) (t : Fin 8) : Module.Dual F (D U pos.Q) :=
  pointD fam (idx t) + (lin (oddLabel (idx t))).comp ρ

theorem newPoint_apply (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (ρ : D U pos.Q →ₗ[F] Word 4) (t : Fin 8) (z : D U pos.Q) :
    newPoint fam idx ρ t z =
      pointD fam (idx t) z + lin (oddLabel (idx t)) (ρ z) := rfl

theorem same_f (P : Placement pts) (mt : Matches pos ch P v h o M)
    (ρ : D U pos.Q →ₗ[F] Word 4) (hf : ρ (fDir pos) = back P M o 0) :
    candidate (profileList P) v h o =
      List.ofFn (readNat ch (back P M o) ρ (fDir pos)) := by
  have eq : readNat ch (back P M o) ρ (fDir pos) = physicalAt pos ch P M o := by
    funext j
    change mult ch pos.f.val (labelsBack (rowMap (back P M o) (ρ (fDir pos))) j) =
      mult ch pos.f.val (labelsBack (back P M o) j)
    rw [hf, rowMap_f]
  rw [eq]
  exact mt.orderedEq

theorem same_f_sign {fam : Family pos ch} {P : Placement pts}
    (idx : Fin 8 ≃ Fin 8) (ρ : D U pos.Q →ₗ[F] Word 4)
    (hf : ρ (fDir pos) = back P M o 0) (t : Fin 8)
    (pt : PointAt fam P v h o M t (idx t)) :
    pointSign (candidate (profileList P) v h o) t =
      sign (newPoint fam idx ρ t (fDir pos)) := by
  rw [pt.corrected, newPoint_apply, hf, sign_add, correction, mul_comm]

theorem read_total (p : Parent C U) (fam : Family pos ch)
    (G : Word 4 ≃ᵃ[F] Word 4) (ρ : D U pos.Q →ₗ[F] Word 4)
    (z : D U pos.Q) (nz : z.val ≠ 0) :
    (∑ j, readRow ch G ρ z j) = targetMass pos z := by
  have eq := (labelsBack (rowMap G (ρ z))).sum_comp (mass ch z.val.val)
  exact eq.trans (old_laws p fam z nz 0).1

/-- Translation changes the character, never the correspondence of odd labels. -/
theorem common_dual {G : Word 4 ≃ᵃ[F] Word 4} {t i : Fin 8}
    (d : DualMatch G t i) (r : Word 4) : DualMatch (rowMap G r) t i := by
  unfold DualMatch rowMap
  rw [place_linear]
  exact d

theorem read_odd (p : Parent C U) (fam : Family pos ch)
    (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (ρ : D U pos.Q →ₗ[F] Word 4)
    (z : D U pos.Q) (nz : z.val ≠ 0) (t : Fin 8)
    (d : DualMatch G t (idx t)) (tab : SignTable fam (idx t)) :
    hat (readRow ch G ρ z) (oddLabel t) =
      -2 * factor pos (fam.tag (idx t)) z * sign (newPoint fam idx ρ t z) := by
  have eq := signed_transport (common_dual d (ρ z)) (mass ch z.val.val)
  have atZero : rowMap G (ρ z) 0 = ρ z := by rw [rowMap_apply,map_zero,zero_add]
  change hat (readRow ch G ρ z) (oddLabel t) =
    correction (rowMap G (ρ z)) (idx t) * hat (mass ch z.val.val) (oddLabel (idx t)) at eq
  rw [eq, (old_laws p fam z nz (idx t)).2, score_factor tab z nz,
    correction, atZero, newPoint_apply, sign_add]
  ring

/-- One coordinate system for all seven rows. The stored PointAt also
    retains the original physical quintet, the old spectrum and the tag. -/
structure SevenRows (fam : Family pos ch) (P : Placement pts) (v h o : Label)
    (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (ρ : D U pos.Q →ₗ[F] Word 4) : Prop where
  seven : (Finset.univ.erase (0 : D U pos.Q)).card = 7
  first : bD (bits 1) = fDir pos
  second : bD (bits 2) = eDir pos
  originF : ρ (fDir pos) = back P M o 0
  originE : ρ (eDir pos) = 0
  originH : ρ (bD (bits 4)) = 0
  inK : ∀ z, ρ z ∈ oldK ch
  points : ∀ t, PointAt fam P v h o M t (idx t)
  dual : ∀ (z : D U pos.Q) (t : Fin 8), DualMatch (rowMap (back P M o) (ρ z)) t (idx t)
  candidateEq : candidate (profileList P) v h o =
    List.ofFn (readNat ch (back P M o) ρ (fDir pos))
  pointSigns : ∀ t, pointSign (candidate (profileList P) v h o) t =
    sign (newPoint fam idx ρ t (fDir pos))
  totals : ∀ z : D U pos.Q, z.val ≠ 0 →
    (∑ j, readRow ch (back P M o) ρ z j) = targetMass pos z
  odd : ∀ z : D U pos.Q, z.val ≠ 0 → ∀ t : Fin 8,
    hat (readRow ch (back P M o) ρ z) (oddLabel t) =
      -2 * factor pos (fam.tag (idx t)) z * sign (newPoint fam idx ρ t z)

theorem transport_at (cell : Intrinsic.Cell C U 34) (fam : Family pos ch)
    (P : Placement pts) (br : Bridge pos ch P v h o M) (mt : Matches pos ch P v h o M)
    (idx : Fin 8 ≃ Fin 8) (ptsAt : ∀ t, PointAt fam P v h o M t (idx t)) :
    ∃ (bD : Word 3 ≃ₗ[F] D U pos.Q) (ρ : D U pos.Q →ₗ[F] Word 4),
      SevenRows fam P v h o M idx bD ρ := by
  have p := (cell_iff.mp cell).1
  obtain ⟨seven,bD,bf,be⟩ := direction_basis cell pos
  obtain ⟨ρ,hf,he,hh,hk⟩ := shift_exists p ch pos (back P M o) br.origin bD bf be
  refine ⟨bD,ρ,seven,bf,be,hf,he,hh,hk,ptsAt,?_,same_f P mt ρ hf,?_,?_,?_⟩
  · exact fun z t => common_dual (ptsAt t).phase.dual (ρ z)
  · exact fun t => same_f_sign idx ρ hf t (ptsAt t)
  · exact read_total p fam (back P M o) ρ
  · exact fun z nz t => read_odd p fam (back P M o) idx ρ z nz t
      (ptsAt t).phase.dual (ptsAt t).table

def WithRows (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ (newToOld : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ : D U pos.Q →ₗ[F] Word 4), SevenRows fam P v h o M newToOld bD ρ

theorem transport_of_points (cell : Intrinsic.Cell C U 34) (fam : Family pos ch)
    (P : Placement pts) (points : WithPoints fam P) : WithRows fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,idx,pt⟩ :=
    points
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,idx,
    transport_at cell fam P br mt idx pt⟩

theorem transport_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithRows fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,points⟩ :=
    points_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    transport_of_points cell fam P points⟩

#check old_laws
#check score_factor
#check direction_basis
#check shift_exists
#check rowMap_apply
#check rowMap_f
#check newPoint_apply
#check same_f
#check same_f_sign
#check read_total
#check common_dual
#check read_odd
#check transport_at
#check transport_of_points
#check transport_of_leaf
#print axioms old_laws
#print axioms score_factor
#print axioms direction_basis
#print axioms shift_exists
#print axioms rowMap_apply
#print axioms rowMap_f
#print axioms newPoint_apply
#print axioms same_f
#print axioms same_f_sign
#print axioms read_total
#print axioms common_dual
#print axioms read_odd
#print axioms transport_at
#print axioms transport_of_points
#print axioms transport_of_leaf

end
end Binary73.F4Transport72

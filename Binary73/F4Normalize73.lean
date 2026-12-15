import Binary73.F4Transport72
import Binary73.Keys52

namespace Binary73.F4Normalize73
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open Coincident52 (Mask validMask masks_count gauge gauge_eval alt)
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

variable {C : BinaryCode 73} {U Q : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}

variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ : D U pos.Q →ₗ[F] Word 4}

/-- A, B, C are the values at f, e, bD(4), in the NEW order t. -/
def truth (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (ρ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) : Word 8 :=
  fun t => newPoint fam idx ρ t z

def beta (w : Word 8) : Label := gauge (w 0) (w 1)

theorem beta_eval (w : Word 8) (t : Fin 8) :
    lin (oddLabel t) (smallWord (beta w)) = w 0 + alt t * (w 0 + w 1) :=
  (lin_dot _ _).trans (gauge_eval t (w 0) (w 1))

private theorem beta_cancel (w : Word 8) :
    w 0 + lin (oddLabel 0) (smallWord (beta w)) = 0 ∧
    w 1 + lin (oddLabel 1) (smallWord (beta w)) = 0 := by
  rw [beta_eval, beta_eval]
  exact (by decide : ∀ a b : F, a + (a + alt 0 * (a + b)) = 0 ∧
    b + (a + alt 1 * (a + b)) = 0) (w 0) (w 1)

def coord (b : Word 3 ≃ₗ[F] D U Q) (i : Fin 3) : Module.Dual F (D U Q) :=
  let proj : Module.Dual F (Word 3) := LinearMap.proj i
  proj.comp b.symm.toLinearMap

private theorem coord_apply (b : Word 3 ≃ₗ[F] D U Q) (i : Fin 3) (x : Word 3) :
    coord b i (b x) = x i := by
  change (b.symm (b x)) i = x i
  rw [LinearEquiv.symm_apply_apply]

/-- The two masks prescribe independent translations, extended linearly on D. -/
def adjust (b : Word 3 ≃ₗ[F] D U Q) (wB wC : Word 8) : D U Q →ₗ[F] Word 4 :=
  (coord b 1).smulRight (smallWord (beta wB)) +
  (coord b 2).smulRight (smallWord (beta wC))

theorem adjust_basis (bf : bD (bits 1) = fDir pos) (be : bD (bits 2) = eDir pos)
    (wB wC : Word 8) :
    adjust bD wB wC (fDir pos) = 0 ∧
    adjust bD wB wC (eDir pos) = smallWord (beta wB) ∧
    adjust bD wB wC (bD (bits 4)) = smallWord (beta wC) := by
  rw [← bf, ← be]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [adjust, LinearMap.add_apply, LinearMap.smulRight_apply, coord_apply,
      show (bits 1 : Word 3) 1 = 0 by decide, show (bits 1 : Word 3) 2 = 0 by decide,
      show (bits 2 : Word 3) 1 = 1 by decide, show (bits 2 : Word 3) 2 = 0 by decide,
      show (bits 4 : Word 3) 1 = 0 by decide, show (bits 4 : Word 3) 2 = 1 by decide,
      zero_smul, one_smul, zero_add, add_zero]

private theorem add_K (p : Parent C U) {x y : Word 4}
    (hx : x ∈ oldK ch) (hy : y ∈ oldK ch) : x + y ∈ oldK ch := by
  rw [oldK, chartK_eq p ch] at hx hy ⊢
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨i ^^^ j,?_,?_⟩
  · exact (by decide +kernel : ∀ a b : Label, a ∈ ({0,1,2,3} : Finset Label) →
      b ∈ ({0,1,2,3} : Finset Label) → a ^^^ b ∈ ({0,1,2,3} : Finset Label)) i j hi hj
  · apply ch.a.injective
    rw [map_add]
    exact chart_xor ch.a i j

private theorem scale_beta_K (p : Parent C U) (ch : Chart C U) (w : Word 8) (c : F) :
    c • smallWord (beta w) ∈ oldK ch := by
  rw [oldK, chartK_eq p ch]
  rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) c with rfl | rfl
  · rw [zero_smul]
    exact Finset.mem_image.mpr ⟨0, by simp, by decide⟩
  · rw [one_smul]
    exact Finset.mem_image.mpr ⟨beta w,
      (by decide : ∀ a b : F, gauge a b ∈ ({0,1,2,3} : Finset Label)) (w 0) (w 1), rfl⟩

theorem adjust_K (p : Parent C U) (ch : Chart C U) (b : Word 3 ≃ₗ[F] D U Q)
    (wB wC : Word 8) (z : D U Q) : adjust b wB wC z ∈ oldK ch := by
  rw [adjust, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply]
  exact add_K p (scale_beta_K p ch wB _) (scale_beta_K p ch wC _)

/-- G(K)=K and G(0) in K give J(K) contained in K, where J=G.linear. -/
theorem linear_K (p : Parent C U) (br : Bridge pos ch P v h o M)
    {x : Word 4} (hx : x ∈ oldK ch) : (back P M o).linear x ∈ oldK ch := by
  let G := back P M o
  have gx : G x ∈ (oldK ch).image (back P M o) := Finset.mem_image_of_mem (back P M o) hx
  rw [br.stable] at gx
  have hu : G x + G 0 ∈ oldK ch := add_K p gx br.origin
  have eq := G.map_vadd (0 : Word 4) x
  change G (x + 0) = G.linear x + G 0 at eq
  rw [add_zero] at eq
  have twice : G 0 + G 0 = 0 := by funext j; exact (by decide : ∀ a : F, a+a=0) (G 0 j)
  rw [eq, add_assoc, twice, add_zero] at hu
  exact hu

/-- The change of origin in the old coordinates is Jγ, not γ. -/
def moved (G : Word 4 ≃ᵃ[F] Word 4) (ρ γ : D U Q →ₗ[F] Word 4) : D U Q →ₗ[F] Word 4 :=
  ρ + G.linear.toLinearMap.comp γ

theorem moved_apply (G : Word 4 ≃ᵃ[F] Word 4) (ρ γ : D U Q →ₗ[F] Word 4)
    (z : D U Q) : moved G ρ γ z = ρ z + G.linear (γ z) := rfl

def shiftLabels (r : Word 4) : Label ≃ Label :=
  labelsBack (place (LinearEquiv.refl F (Word 4)) r)

theorem shift_word (r : Word 4) (j : Label) :
    smallWord (shiftLabels r j) = smallWord j + r := by
  rw [shiftLabels, labelsBack_word, place_apply] <;> rfl

theorem reindex_row (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (ρ γ : D U Q →ₗ[F] Word 4) (z : D U Q) (j : Label) :
    readNat ch G (moved G ρ γ) z j = readNat ch G ρ z (shiftLabels (γ z) j) := by
  unfold readNat
  apply congrArg (mult ch z.val.val)
  have inj : Function.Injective smallWord := Example50.enumSmall.injective
  apply inj
  rw [labelsBack_word, labelsBack_word, shift_word, rowMap_apply, rowMap_apply,
    moved_apply, map_add]
  abel

theorem point_change (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (G : Word 4 ≃ᵃ[F] Word 4) (ρ γ : D U pos.Q →ₗ[F] Word 4)
    (z : D U pos.Q) (t : Fin 8) (d : DualMatch G t (idx t)) :
    truth fam idx (moved G ρ γ) z t =
      truth fam idx ρ z t + lin (oddLabel t) (γ z) := by
  unfold truth
  rw [newPoint_apply, newPoint_apply, moved_apply, map_add, dual_read d, add_assoc]

theorem clear_pair (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (G : Word 4 ≃ᵃ[F] Word 4) (ρ γ : D U pos.Q →ₗ[F] Word 4)
    (dual : ∀ t, DualMatch G t (idx t)) (z : D U pos.Q)
    (hz : γ z = smallWord (beta (truth fam idx ρ z))) :
    truth fam idx (moved G ρ γ) z 0 = 0 ∧ truth fam idx (moved G ρ γ) z 1 = 0 := by
  rw [point_change fam idx G ρ γ z 0 (dual 0), point_change fam idx G ρ γ z 1 (dual 1), hz]
  exact beta_cancel _

/-- Inversion only at x=0. Its right hand side is divisible by eight. -/
theorem even_from_odd (k : Label → ℕ) (w : Word 8)
    (coeff : ∀ t : Fin 8, hat (fun j => (k j : ℤ)) (oddLabel t) = -2 * sign (w t)) :
    (∑ t, w t) = 0 := by
  have inv := FZero.inverse (FZero.difference k) 0
  have ht (t : Fin 8) : FZero.transform (FZero.difference k) t = -2 * sign (w t) :=
    (odd_transform k t).symm.trans (coeff t)
  have c0 : ∀ t : Fin 8, FZero.chi t 0 = 1 := by decide
  simp only [ht, c0, one_mul, ← Finset.mul_sum] at inv
  have sm := signed_univ w
  change (∑ t, sign (w t)) = (8 : ℤ) - 2 * (wt w : ℤ) at sm
  rw [sm] at inv
  have ev : wt w % 2 = 0 := by omega
  rw [parityWeight]
  change ((wt w : ℕ) : ZMod 2) = 0
  rw [← ZMod.natCast_mod (wt w) 2, ev, Nat.cast_zero]

def EvenABC (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (σ : D U pos.Q →ₗ[F] Word 4) : Prop :=
  (∑ t, truth fam idx σ (fDir pos) t) = 0 ∧
  (∑ t, truth fam idx σ (eDir pos) t) = 0 ∧
  (∑ t, truth fam idx σ (bD (bits 4)) t) = 0

/-- Only H, H+f and H+e use the ordinary coefficient. The same argument
    works for any common linear choice of row origins σ. -/
theorem abc_even (p : Parent C U) (s : SevenRows fam P v h o M idx bD ρ)
    (σ : D U pos.Q →ₗ[F] Word 4) : EvenABC fam idx bD σ := by
  have regular (x : Word 3) (n0 : x ≠ 0) (n1 : x ≠ bits 1) (n2 : x ≠ bits 2) :
      (∑ t, truth fam idx σ (bD x) t) = 0 := by
    have nz : (bD x).val ≠ 0 := by
      intro he
      exact n0 (bD.injective ((Subtype.ext he : bD x = 0).trans (map_zero bD).symm))
    have nf : (bD x).val ≠ pos.f := by
      intro he
      exact n1 (bD.injective ((Subtype.ext he : bD x = fDir pos).trans s.first.symm))
    have ne : (bD x).val ≠ pos.e := by
      intro he
      exact n2 (bD.injective ((Subtype.ext he : bD x = eDir pos).trans s.second.symm))
    apply even_from_odd (readNat ch (back P M o) σ (bD x)) (truth fam idx σ (bD x))
    intro t
    have ht := read_odd p fam (back P M o) idx σ (bD x) nz t
      (s.points t).phase.dual (s.points t).table
    rw [factor, if_neg nf, if_neg ne, mul_one] at ht
    exact ht
  have h4 := regular (bits 4) (by decide) (by decide) (by decide)
  have h5 := regular ((bits 4 : Word 3) + bits 1) (by decide) (by decide) (by decide)
  have h6 := regular ((bits 4 : Word 3) + bits 2) (by decide) (by decide) (by decide)
  have sums (x y : D U pos.Q) :
      (∑ t, truth fam idx σ (x+y) t) =
        (∑ t, truth fam idx σ x t) + (∑ t, truth fam idx σ y t) := by
    simp only [truth, map_add, Finset.sum_add_distrib]
  rw [map_add, s.first, sums, h4, zero_add] at h5
  rw [map_add, s.second, sums, h4, zero_add] at h6
  exact ⟨h5,h6,h4⟩

/-- Use just the bit convention and the mask predicate of Keys52. -/
theorem valid_iff (w : Word 8) :
    validMask (cube.symm w) ↔ w 0 = 0 ∧ w 1 = 0 ∧ (∑ t, w t) = 0 := by
  obtain ⟨m,rfl⟩ := cube.surjective w
  rw [Equiv.symm_apply_apply]
  exact (by decide +kernel : ∀ a : Mask, validMask a ↔
    (bits a.val : Word 8) 0 = 0 ∧ (bits a.val : Word 8) 1 = 0 ∧
    (∑ t, (bits a.val : Word 8) t) = 0) m

theorem mask_count : (Finset.univ.filter validMask).card = 32 := masks_count

/-- Keep SevenRows at ρ. At σ the e and H origins may no longer be zero.
    The tag and all phase data still use exactly idx and fam. -/
structure Normalized (fam : Family pos ch) (P : Placement pts) (v h o : Label)
    (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (ρ γ σ : D U pos.Q →ₗ[F] Word 4) : Prop where
  original : SevenRows fam P v h o M idx bD ρ
  shiftEq : σ = moved (back P M o) ρ γ
  fixF : γ (fDir pos) = 0
  gaugeB : γ (eDir pos) = smallWord (beta (truth fam idx ρ (eDir pos)))
  gaugeC : γ (bD (bits 4)) = smallWord (beta (truth fam idx ρ (bD (bits 4))))
  shiftK : ∀ z, γ z ∈ oldK ch
  inK : ∀ z, σ z ∈ oldK ch
  originF : σ (fDir pos) = back P M o 0
  reindex : ∀ z j, readNat ch (back P M o) σ z j =
    readNat ch (back P M o) ρ z (shiftLabels (γ z) j)
  correctionEq : ∀ z t, truth fam idx σ z t =
    truth fam idx ρ z t + lin (oddLabel t) (γ z)
  originalEven : EvenABC fam idx bD ρ
  shiftedEven : EvenABC fam idx bD σ
  keepA : truth fam idx σ (fDir pos) = truth fam idx ρ (fDir pos)
  zeroB : truth fam idx σ (eDir pos) 0 = 0 ∧ truth fam idx σ (eDir pos) 1 = 0
  zeroC : truth fam idx σ (bD (bits 4)) 0 = 0 ∧ truth fam idx σ (bD (bits 4)) 1 = 0
  validB : validMask (cube.symm (truth fam idx σ (eDir pos)))
  validC : validMask (cube.symm (truth fam idx σ (bD (bits 4))))
  keepRow : readNat ch (back P M o) σ (fDir pos) =
    readNat ch (back P M o) ρ (fDir pos)
  candidateEq : candidate (profileList P) v h o =
    List.ofFn (readNat ch (back P M o) σ (fDir pos))
  pointSigns : ∀ t, pointSign (candidate (profileList P) v h o) t =
    sign (newPoint fam idx σ t (fDir pos))
  dual : ∀ (z : D U pos.Q) (t : Fin 8), DualMatch (rowMap (back P M o) (σ z)) t (idx t)
  totals : ∀ z : D U pos.Q, z.val ≠ 0 →
    (∑ j, readRow ch (back P M o) σ z j) = targetMass pos z
  odd : ∀ z : D U pos.Q, z.val ≠ 0 → ∀ t : Fin 8,
    hat (readRow ch (back P M o) σ z) (oddLabel t) =
      -2 * factor pos (fam.tag (idx t)) z * sign (newPoint fam idx σ t z)

theorem normalize_at (p : Parent C U) (br : Bridge pos ch P v h o M)
    (mt : Matches pos ch P v h o M) (s : SevenRows fam P v h o M idx bD ρ) :
    ∃ γ σ : D U pos.Q →ₗ[F] Word 4, Normalized fam P v h o M idx bD ρ γ σ := by
  let G := back P M o
  let wB := truth fam idx ρ (eDir pos)
  let wC := truth fam idx ρ (bD (bits 4))
  let γ := adjust bD wB wC
  let σ := moved G ρ γ
  obtain ⟨gf,ge,gh⟩ := adjust_basis s.first s.second wB wC
  have gk : ∀ z, γ z ∈ oldK ch := adjust_K p ch bD wB wC
  have sk (z : D U pos.Q) : σ z ∈ oldK ch :=
    add_K p (s.inK z) (linear_K p br (gk z))
  have sf : σ (fDir pos) = back P M o 0 := by
    change ρ (fDir pos) + G.linear (adjust bD wB wC (fDir pos)) = _
    rw [gf, map_zero, add_zero, s.originF]
  have dual (t : Fin 8) : DualMatch G t (idx t) := (s.points t).phase.dual
  have zb := clear_pair fam idx G ρ γ dual (eDir pos) ge
  have zc := clear_pair fam idx G ρ γ dual (bD (bits 4)) gh
  have even := abc_even p s σ
  have keep : truth fam idx σ (fDir pos) = truth fam idx ρ (fDir pos) := by
    funext t
    unfold truth
    rw [newPoint_apply, newPoint_apply, sf, s.originF]
  have same : readNat ch G σ (fDir pos) = readNat ch G ρ (fDir pos) := by
    funext j
    unfold readNat
    rw [sf, s.originF]
  refine ⟨γ,σ,?_⟩
  exact {
    original := s
    shiftEq := rfl
    fixF := gf
    gaugeB := ge
    gaugeC := gh
    shiftK := gk
    inK := sk
    originF := sf
    reindex := reindex_row ch G ρ γ
    correctionEq := fun z t => point_change fam idx G ρ γ z t (dual t)
    originalEven := abc_even p s ρ
    shiftedEven := even
    keepA := keep
    zeroB := zb
    zeroC := zc
    validB := (valid_iff _).mpr ⟨zb.1,zb.2,even.2.1⟩
    validC := (valid_iff _).mpr ⟨zc.1,zc.2,even.2.2⟩
    keepRow := same
    candidateEq := same_f P mt σ sf
    pointSigns := fun t => same_f_sign idx σ sf t (s.points t)
    dual := fun z t => common_dual (dual t) (σ z)
    totals := read_total p fam G σ
    odd := fun z nz t => read_odd p fam G idx σ z nz t (dual t) (s.points t).table }

def WithNormalized (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ (newToOld : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4), Normalized fam P v h o M newToOld bD ρ γ σ

theorem normalize_of_rows (p : Parent C U) (fam : Family pos ch)
    (P : Placement pts) (rows : WithRows fam P) : WithNormalized fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,s⟩ := rows
  obtain ⟨γ,σ,norm⟩ := normalize_at p br mt s
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,norm⟩

theorem normalize_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithNormalized fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,rows⟩ :=
    transport_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    normalize_of_rows (cell_iff.mp cell).1 fam P rows⟩

#check beta_eval
#check adjust_basis
#check adjust_K
#check linear_K
#check moved_apply
#check shift_word
#check reindex_row
#check point_change
#check clear_pair
#check even_from_odd
#check abc_even
#check valid_iff
#check mask_count
#check normalize_at
#check normalize_of_rows
#check normalize_of_leaf
#print axioms beta_eval
#print axioms adjust_basis
#print axioms adjust_K
#print axioms linear_K
#print axioms moved_apply
#print axioms shift_word
#print axioms reindex_row
#print axioms point_change
#print axioms clear_pair
#print axioms even_from_odd
#print axioms abc_even
#print axioms valid_iff
#print axioms mask_count
#print axioms normalize_at
#print axioms normalize_of_rows
#print axioms normalize_of_leaf

end
end Binary73.F4Normalize73

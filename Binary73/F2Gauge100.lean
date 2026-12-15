import Binary73.F2Chart100

namespace Binary73.F2E1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U Q : Submodule F C} {ch : Chart C U} {pos : Position C U}
variable {fam : Family pos ch} {idx : Fin 8 ≃ Fin 8} {G : Word 4 ≃ᵃ[F] Word 4}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {σ : D U pos.Q →ₗ[F] Word 4}

open Coincident52 (gauge)
private theorem coordinate (b : Word 3 ≃ₗ[F] D U Q) (i : Fin 3) (x : Word 3) :
    coord b i (b x) = x i := by
  change (b.symm (b x)) i = x i
  rw [LinearEquiv.symm_apply_apply]

private theorem add_inside (p : Parent C U) {x y : Word 4}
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

private theorem scale_inside (p : Parent C U) (ch : Chart C U) (w : Word 8) (c : F) :
    c • smallWord (beta w) ∈ oldK ch := by
  rw [oldK, chartK_eq p ch]
  rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) c with rfl | rfl
  · rw [zero_smul]
    exact Finset.mem_image.mpr ⟨0, by simp, by decide⟩
  · rw [one_smul]
    exact Finset.mem_image.mpr ⟨beta w,
      (by decide : ∀ a b : F, gauge a b ∈ ({0,1,2,3} : Finset Label)) (w 0) (w 1), rfl⟩

theorem even_three (p : Parent C U) (fam : Family pos ch) (first : bD (bits 1) = fDir pos)
    (second : bD (bits 2) = eDir pos) (dual : ∀ t, DualMatch G t (idx t))
    (σ : D U pos.Q →ₗ[F] Word 4) : EvenABC fam idx bD σ := by
  have regular (x : Word 3) (n0 : x ≠ 0) (n1 : x ≠ bits 1) (n2 : x ≠ bits 2) :
      (∑ t, truth fam idx σ (bD x) t) = 0 := by
    have nz : (bD x).val ≠ 0 := by
      intro he
      exact n0 (bD.injective ((Subtype.ext he : bD x = 0).trans (map_zero bD).symm))
    have nf : (bD x).val ≠ pos.f := by
      intro he
      exact n1 (bD.injective ((Subtype.ext he : bD x = fDir pos).trans first.symm))
    have ne : (bD x).val ≠ pos.e := by
      intro he
      exact n2 (bD.injective ((Subtype.ext he : bD x = eDir pos).trans second.symm))
    apply even_from_odd (readNat ch G σ (bD x)) (truth fam idx σ (bD x))
    intro t
    have ht := read_odd p fam G idx σ (bD x) nz t
      (dual t) (sign_table p fam (idx t))
    rw [factor, if_neg nf, if_neg ne, mul_one] at ht
    exact ht
  have h4 := regular (bits 4) (by decide) (by decide) (by decide)
  have h5 := regular ((bits 4 : Word 3) + bits 1) (by decide) (by decide) (by decide)
  have h6 := regular ((bits 4 : Word 3) + bits 2) (by decide) (by decide) (by decide)
  have sums (x y : D U pos.Q) :
      (∑ t, truth fam idx σ (x+y) t) =
        (∑ t, truth fam idx σ x t) + (∑ t, truth fam idx σ y t) := by
    simp only [truth, map_add, Finset.sum_add_distrib]
  rw [map_add, first, sums, h4, zero_add] at h5
  rw [map_add, second, sums, h4, zero_add] at h6
  exact ⟨h5,h6,h4⟩


/-- All three masks are gauged together. The translation is a linear map
    on D, including on the two sums involving f. -/
theorem gauge_three (p : Parent C U) (fam : Family pos ch) (st : Stable ch G)
    (first : bD (bits 1) = fDir pos) (second : bD (bits 2) = eDir pos)
    (dual : ∀ t, DualMatch G t (idx t)) :
    ∃ σ : D U pos.Q →ₗ[F] Word 4, (∀ z, σ z ∈ oldK ch) ∧
      rowMask fam idx σ (fDir pos) ∈ masksBC ∧ rowMask fam idx σ (eDir pos) ∈ masksBC ∧
      rowMask fam idx σ (bD (bits 4)) ∈ masksBC := by
  let w := truth fam idx 0
  let a := w (fDir pos)
  let b := w (eDir pos)
  let c := w (bD (bits 4))
  let γ : D U pos.Q →ₗ[F] Word 4 :=
    (coord bD 0).smulRight (smallWord (beta a)) + adjust bD b c
  let σ := moved G 0 γ
  obtain ⟨hf,he,hh⟩ := adjust_basis first second b c
  have ca : coord bD 0 (fDir pos) = 1 := by
    rw [← first,coordinate] <;> decide
  have cb : coord bD 0 (eDir pos) = 0 := by
    rw [← second,coordinate] <;> decide
  have cc : coord bD 0 (bD (bits 4)) = 0 := by
    rw [coordinate] <;> decide
  have ga : γ (fDir pos) = smallWord (beta a) := by
    rw [show γ (fDir pos) = coord bD 0 (fDir pos) • smallWord (beta a) + adjust bD b c (fDir pos) from rfl,
      ca,one_smul,hf,add_zero]
  have gb : γ (eDir pos) = smallWord (beta b) := by
    rw [show γ (eDir pos) = coord bD 0 (eDir pos) • smallWord (beta a) + adjust bD b c (eDir pos) from rfl,
      cb,zero_smul,he,zero_add]
  have gc : γ (bD (bits 4)) = smallWord (beta c) := by
    rw [show γ (bD (bits 4)) = coord bD 0 (bD (bits 4)) • smallWord (beta a) +
      adjust bD b c (bD (bits 4)) from rfl,cc,zero_smul,hh,zero_add]
  have sk (z : D U pos.Q) : σ z ∈ oldK ch := by
    change (0 : Word 4) + G.linear (γ z) ∈ oldK ch
    rw [zero_add]
    exact st.into (add_inside p (scale_inside p ch a (coord bD 0 z)) (adjust_K p ch bD b c z))
  have v (z : D U pos.Q) (h : γ z = smallWord (beta (w z)))
      (parity : (∑ t, truth fam idx σ z t) = 0) : rowMask fam idx σ z ∈ masksBC := by
    have zz := clear_pair fam idx G 0 γ dual z h
    exact (mem_masksBC _).mpr ((valid_iff _).mpr ⟨zz.1,zz.2,parity⟩)
  have ev := even_three p fam first second dual σ
  exact ⟨σ,sk,v _ ga ev.1,v _ gb ev.2.1,v _ gc ev.2.2⟩

#check even_three
#check gauge_three
#print axioms even_three
#print axioms gauge_three

end
end Binary73.F2E1

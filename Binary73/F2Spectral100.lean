import Binary73.F2Gauge100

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
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}
variable {fam : Family pos ch} {idx : Fin 8 ≃ Fin 8} {G : Word 4 ≃ᵃ[F] Word 4}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {σ : D U pos.Q →ₗ[F] Word 4}

/- General form of the K and spectral arguments of F3Columns93.
   Only stability of the chart and membership of every shift in K enter. -/
theorem stable_linear_image (p : Parent C U) (br : Stable ch G) :
    (oldK ch).image G.linear = oldK ch := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr (fun _ hx => br.into hx)
  · exact (Finset.card_image_of_injective (oldK ch) G.linear.injective).ge

theorem stable_kills_old (p : Parent C U) (br : Stable ch G) (l : Label) :
    killsK ch (oldLabel G l) ↔ killsK ch l := by
  constructor
  · intro kill x hx
    rw [← old_read G l x]
    exact kill _ (br.into hx)
  · intro kill y hy
    rw [← stable_linear_image p br] at hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [old_read]
    exact kill x hx

/-- Nonzero even labels stay nonzero and even. The mod-four class deciding
    the size is read through the vanishing of the character on K. -/
theorem stable_old_small (p : Parent C U) (br : Stable ch G) (i : Fin 7) :
    let m := oldLabel G (label7 i)
    m ≠ 0 ∧ bit m 1 = 0 ∧ (m.val % 4 = 0 ↔ (label7 i).val % 4 = 0) := by
  let l := label7 i
  have nz : oldLabel G l ≠ 0 := by
    intro eq
    obtain ⟨j,hj⟩ := (by decide +kernel : ∀ t : Fin 7, ∃ j : Label, bit (label7 t) j ≠ 0) i
    have ev := old_read G l (smallWord j)
    rw [eq, lin_dot, lin_dot] at ev
    have zero : dot (smallWord 0) (G.linear (smallWord j)) = 0 := by
      obtain ⟨u,hu⟩ := Example50.enumSmall.surjective (G.linear (smallWord j))
      rw [← hu]
      exact bit_zero u
    exact hj (ev.symm.trans zero)
  have low := old_read G (label7 i) (smallWord 1)
  rw [br.fixes, lin_dot, lin_dot] at low
  exact ⟨nz, low.trans ((by decide +kernel : ∀ t : Fin 7, bit (label7 t) 1 = 0) i),
    (kills_iff p ch (oldLabel G l)).symm.trans ((stable_kills_old p br l).trans (kills_iff p ch l))⟩

theorem stable_sites_card (p : Parent C U) (br : Stable ch G) (i : Fin 7) :
    (sitesOf ch G i).card = smallSize i := by
  let m := oldLabel G (label7 i)
  obtain ⟨nz,ev,k0⟩ := stable_old_small p br i
  have count := physical_block_table p ch _ m (labForm_val ch m)
  exact count.trans ((by decide +kernel : ∀ (a : Label) (j : Fin 7),
    a ≠ 0 → bit a 1 = 0 → (a.val % 4 = 0 ↔ (label7 j).val % 4 = 0) →
    (if a = 0 then 8 else if bit a 1 = 1 then 5 else if bit a 2 = 1 then 4 else 3 : ℕ)
      = smallSize j) m i nz ev k0)

private theorem stable_K_add (p : Parent C U) {x y : Word 4}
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

theorem stable_row_K (p : Parent C U) (br : Stable ch G)
    {r : Word 4} (hr : r ∈ oldK ch) (x : Word 4) :
    rowMap G r x ∈ oldK ch ↔ x ∈ oldK ch := by
  let T := rowMap G r
  have into (y : Word 4) (hy : y ∈ oldK ch) : T y ∈ oldK ch := by
    rw [show T y = G.linear y + r from rowMap_apply _ _ _]
    exact stable_K_add p (br.into hy) hr
  have eq : (oldK ch).image T = oldK ch :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr into)
      (Finset.card_image_of_injective (oldK ch) T.injective).ge
  refine ⟨?_, into x⟩
  intro hx
  rw [← eq] at hx
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
  exact (T.injective he) ▸ hy

theorem stable_alpha_back (p : Parent C U) (br : Stable ch G)
    {r : Word 4} (hr : r ∈ oldK ch) (q : F) (j : Label) :
    alpha q 0 (labelsBack (rowMap G r) j) = alpha q 0 j := by
  have eq : qLabel (labelsBack (rowMap G r) j) = qLabel j := by
    apply (by decide : ∀ a b : F, (a = 0 ↔ b = 0) → a = b)
    rw [q_K p ch, q_K p ch, labelsBack_word, stable_row_K p br hr]
  simp only [alpha, eq, bit_zero]

/-- Pull back the *physical* weights, using the actual normalized σ(z). -/
theorem stable_full_weight (p : Parent C U) (br : Stable ch G)
    (inK : ∀ z, σ z ∈ oldK ch)
    (z : D U pos.Q) (nz : z.val ≠ 0) (j : Label) :
    fullRow (qbit z.val.val.val) (readNat ch G σ z) j =
      (wt (z.val.val.val +
        (param ch.a (labelsBack (rowMap G (σ z)) j)).val.val) : ℤ) := by
  rw [weight_split p ch pos.comp z.val nz 0 (zero_phase p ch pos z.val z.property),
    stable_alpha_back p br (inK z)] <;> rfl

theorem stable_count_bounds (p : Parent C U) (br : Stable ch G)
    (σ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) (i : Fin 7) :
    0 ≤ physicalCount ch G σ z i ∧
    physicalCount ch G σ z i ≤ smallSize i := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [← stable_sites_card p br i]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem stable_physical_spectral (p : Parent C U) (br : Stable ch G)
    (inK : ∀ z, σ z ∈ oldK ch)
    (z : D U pos.Q) (nz : z.val ≠ 0) (i : Fin 7) :
    spectral (qbit z.val.val.val) (readNat ch G σ z) (label7 i) =
      16 * ((smallSize i : ℤ) - 2 * (physicalCount ch G σ z i : ℤ)) := by
  let m := oldLabel G (label7 i)
  let w (j : Label) : ℤ := 73 - 2 * (wt (z.val.val.val + (param ch.a j).val.val) : ℤ)
  have raw : hat w m = 16 * ∑ j ∈ sitesOf ch G i, sign (z.val.val.val j) :=
    walsh_index p ch z.val.val (labForm ch m) m (labForm_val ch m)
  have corr : sign (lin m (σ z)) * (16 * ∑ j ∈ sitesOf ch G i, sign (z.val.val.val j)) =
      16 * ∑ j ∈ sitesOf ch G i, sign (slotForm σ m j z) := by
    simp only [slot_apply, sign_add, ← Finset.sum_mul]
    ring
  have counted := site_sum ch G σ z i
  rw [stable_sites_card p br i] at counted
  have transport := transported_hat G (σ z) (label7 i) w
  change hat (fun j => w (labelsBack (rowMap G (σ z)) j)) (label7 i) =
    sign (lin m (σ z)) * hat w m at transport
  unfold spectral
  simp_rw [stable_full_weight (pos := pos) p br inK z nz]
  exact transport.trans ((congrArg (fun a : ℤ => sign (lin m (σ z)) * a) raw).trans
    (corr.trans (congrArg (fun a : ℤ => 16 * a) counted)))

theorem stable_physical_nFour (p : Parent C U) (br : Stable ch G)
    (inK : ∀ z, σ z ∈ oldK ch)
    (z : D U pos.Q) (nz : z.val ≠ 0) (i : Fin 7) :
    nFour (readNat ch G σ z) (alphaSign pos z) i =
      4 * (physicalCount ch G σ z i : ℤ) := by
  have eq := stable_physical_spectral (pos := pos) p br inK z nz i
  rw [spectral_expand, alpha_hat p pos z nz i] at eq
  change 2 * (smallSize i : ℤ) +
      hat (fun j => (readNat ch G σ z j : ℤ)) (label7 i) +
      halfA (alphaSign pos z) i = _
  omega

theorem stable_physical_counts (p : Parent C U) (br : Stable ch G)
    (inK : ∀ z, σ z ∈ oldK ch) (z : D U pos.Q) (nz : z.val ≠ 0) :
    smallCounts (readNat ch G σ z) (alphaSign pos z) =
      some (List.ofFn (physicalCount ch G σ z)) :=
  exact_counts _ _ _ (fun i => (stable_count_bounds (pos := pos) p br σ z i).2) (stable_physical_nFour (pos := pos) p br inK z nz)

#check stable_old_small
#check stable_sites_card
#check stable_full_weight
#check stable_physical_spectral
#check stable_physical_nFour
#check stable_physical_counts
#print axioms stable_old_small
#print axioms stable_sites_card
#print axioms stable_full_weight
#print axioms stable_physical_spectral
#print axioms stable_physical_nFour
#print axioms stable_physical_counts

end
end Binary73.F2E1

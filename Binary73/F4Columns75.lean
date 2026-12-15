import Binary73.F4Diff74
import Binary73.Buckets52

namespace Binary73.F4Columns75
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral)
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false



def smallSize (i : Fin 7) : ℕ := if (label7 i).val % 4 = 2 then 4 else 3

theorem small_order :
    List.ofFn (fun i : Fin 7 => (label7 i).val) = [2,4,6,8,10,12,14] ∧
    List.ofFn smallSize = [4,3,4,3,4,3,4] := by decide +kernel

def halfA (a : ℤ) (i : Fin 7) : ℤ := if (label7 i).val % 4 = 0 then 2*a else 0

def nFour (k : Label → ℕ) (a : ℤ) (i : Fin 7) : ℤ :=
  2 * (smallSize i : ℤ) +
    (∑ j : Label, (k j : ℤ) * sign (dot (bits (label7 i).val : Word 4) (bits j.val))) +
    halfA a i

def smallCounts (k : Label → ℕ) (a : ℤ) : Option (List ℕ) :=
  if ∀ i, nFour k a i % 4 = 0 ∧ 0 ≤ nFour k a i ∧ nFour k a i ≤ 4 * (smallSize i : ℤ)
  then some (List.ofFn fun i => (nFour k a i / 4).toNat)
  else none

/-- A length-checked interface for lists returned by ordinary. -/
def smallCountsList (r : List ℕ) (a : ℤ) : Option (List ℕ) :=
  if r.length = 16 then smallCounts (fun j => (r[j.val]?).getD 0) a else none

theorem list_of_row (k : Label → ℕ) (a : ℤ) :
    smallCountsList (List.ofFn k) a = smallCounts k a := by
  have read : (fun j : Label => ((List.ofFn k)[j.val]?).getD 0) = k := by
    funext j
    rw [List.getElem?_ofFn, dif_pos j.isLt] <;> rfl
  rw [smallCountsList, if_pos (show (List.ofFn k).length = 16 by rw [List.length_ofFn]), read]

theorem exact_counts (k : Label → ℕ) (a : ℤ) (n : Fin 7 → ℕ)
    (bound : ∀ i, n i ≤ smallSize i) (eq : ∀ i, nFour k a i = 4 * (n i : ℤ)) :
    smallCounts k a = some (List.ofFn n) := by
  have ok (i : Fin 7) :
      nFour k a i % 4 = 0 ∧ 0 ≤ nFour k a i ∧ nFour k a i ≤ 4 * (smallSize i : ℤ) := by
    rw [eq i]
    have := bound i
    omega
  have values : (fun i => (nFour k a i / 4).toNat) = n := by
    funext i
    rw [eq i]
    omega
  rw [smallCounts, if_pos ok]
  exact congrArg (fun f : Fin 7 → ℕ => some (List.ofFn f)) values

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U Q : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- The physical label depends on J alone. No direction or origin is supplied. -/
def oldLabel (G : Word 4 ≃ᵃ[F] Word 4) (l : Label) : Label :=
  dualEnum.symm ((lin l).comp G.linear.symm.toLinearMap)

theorem old_form (G : Word 4 ≃ᵃ[F] Word 4) (l : Label) :
    lin (oldLabel G l) = (lin l).comp G.linear.symm.toLinearMap :=
  dualEnum.apply_symm_apply ((lin l).comp G.linear.symm.toLinearMap)

theorem old_read (G : Word 4 ≃ᵃ[F] Word 4) (l : Label) (x : Word 4) :
    lin (oldLabel G l) (G.linear x) = lin l x := by
  rw [old_form]
  change lin l (G.linear.symm (G.linear x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem old_injective (G : Word 4 ≃ᵃ[F] Word 4) : Function.Injective (oldLabel G) := by
  intro l m eq
  have el : lin l = lin m := by
    apply LinearMap.ext
    intro x
    rw [← old_read G l x, ← old_read G m x, eq]
  exact dualEnum.injective el

theorem linear_image (p : Parent C U) (br : Bridge pos ch P v h o M) :
    (oldK ch).image (back P M o).linear = oldK ch := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr (fun _ hx => linear_K p br hx)
  · exact (Finset.card_image_of_injective (oldK ch) (back P M o).linear.injective).ge

def killsK (ch : Chart C U) (l : Label) : Prop :=
  ∀ x ∈ oldK ch, lin l x = 0

theorem kills_iff (p : Parent C U) (ch : Chart C U) (l : Label) :
    killsK ch l ↔ l.val % 4 = 0 := by
  rw [killsK, oldK, chartK_eq p ch]
  simp only [Finset.forall_mem_image, lin_dot]
  exact (by decide +kernel : ∀ m : Label,
    (∀ i ∈ ({0,1,2,3} : Finset Label), bit m i = 0) ↔ m.val % 4 = 0) l

theorem kills_old (p : Parent C U) (br : Bridge pos ch P v h o M) (l : Label) :
    killsK ch (oldLabel (back P M o) l) ↔ killsK ch l := by
  constructor
  · intro kill x hx
    rw [← old_read (back P M o) l x]
    exact kill _ (linear_K p br hx)
  · intro kill y hy
    rw [← linear_image p br] at hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [old_read]
    exact kill x hx

/-- Nonzero even labels stay nonzero and even. The mod-four class deciding
    the size is read through the vanishing of the character on K. -/
theorem old_small (p : Parent C U) (br : Bridge pos ch P v h o M) (i : Fin 7) :
    let m := oldLabel (back P M o) (label7 i)
    m ≠ 0 ∧ bit m 1 = 0 ∧ (m.val % 4 = 0 ↔ (label7 i).val % 4 = 0) := by
  let G := back P M o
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
  have low := old_read (back P M o) (label7 i) (smallWord 1)
  rw [br.fixes, lin_dot, lin_dot] at low
  exact ⟨nz, low.trans ((by decide +kernel : ∀ t : Fin 7, bit (label7 t) 1 = 0) i),
    (kills_iff p ch (oldLabel G l)).symm.trans ((kills_old p br l).trans (kills_iff p ch l))⟩

def sitesOf (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4) (i : Fin 7) : Finset (Fin 73) :=
  blockSize ch (oldLabel G (label7 i))

theorem sites_card (p : Parent C U) (br : Bridge pos ch P v h o M) (i : Fin 7) :
    (sitesOf ch (back P M o) i).card = smallSize i := by
  let m := oldLabel (back P M o) (label7 i)
  obtain ⟨nz,ev,k0⟩ := old_small p br i
  have count := physical_block_table p ch _ m (labForm_val ch m)
  exact count.trans ((by decide +kernel : ∀ (a : Label) (j : Fin 7),
    a ≠ 0 → bit a 1 = 0 → (a.val % 4 = 0 ↔ (label7 j).val % 4 = 0) →
    (if a = 0 then 8 else if bit a 1 = 1 then 5 else if bit a 2 = 1 then 4 else 3 : ℕ)
      = smallSize j) m i nz ev k0)

/-- The half-weight label vanishes precisely on the four points of K. -/
theorem q_K (p : Parent C U) (ch : Chart C U) (j : Label) :
    qLabel j = 0 ↔ smallWord j ∈ oldK ch := by
  have inj : Function.Injective smallWord := Example50.enumSmall.injective
  rw [oldK, chartK_eq p ch, Finset.mem_image]
  have q := (by decide +kernel : ∀ a : Label, qLabel a = 0 ↔
    a ∈ ({0,1,2,3} : Finset Label)) j
  constructor
  · exact fun hq => ⟨j,q.mp hq,rfl⟩
  · rintro ⟨i,hi,eq⟩
    exact q.mpr ((inj eq) ▸ hi)

private theorem K_add (p : Parent C U) {x y : Word 4}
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

theorem row_K (p : Parent C U) (br : Bridge pos ch P v h o M)
    {r : Word 4} (hr : r ∈ oldK ch) (x : Word 4) :
    rowMap (back P M o) r x ∈ oldK ch ↔ x ∈ oldK ch := by
  let T := rowMap (back P M o) r
  have into (y : Word 4) (hy : y ∈ oldK ch) : T y ∈ oldK ch := by
    rw [show T y = (back P M o).linear y + r from rowMap_apply _ _ _]
    exact K_add p (linear_K p br hy) hr
  have eq : (oldK ch).image T = oldK ch :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr into)
      (Finset.card_image_of_injective (oldK ch) T.injective).ge
  refine ⟨?_, into x⟩
  intro hx
  rw [← eq] at hx
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
  exact (T.injective he) ▸ hy

theorem alpha_back (p : Parent C U) (br : Bridge pos ch P v h o M)
    {r : Word 4} (hr : r ∈ oldK ch) (q : F) (j : Label) :
    alpha q 0 (labelsBack (rowMap (back P M o) r) j) = alpha q 0 j := by
  have eq : qLabel (labelsBack (rowMap (back P M o) r) j) = qLabel j := by
    apply (by decide : ∀ a b : F, (a = 0 ↔ b = 0) → a = b)
    rw [q_K p ch, q_K p ch, labelsBack_word, row_K p br hr]
  simp only [alpha, eq, bit_zero]

/-- Pull back the *physical* weights, using the actual normalized σ(z). -/
theorem full_weight (p : Parent C U) (br : Bridge pos ch P v h o M)
    (n : Normalized fam P v h o M idx bD ρ γ σ)
    (z : D U pos.Q) (nz : z.val ≠ 0) (j : Label) :
    fullRow (qbit z.val.val.val) (readNat ch (back P M o) σ z) j =
      (wt (z.val.val.val +
        (param ch.a (labelsBack (rowMap (back P M o) (σ z)) j)).val.val) : ℤ) := by
  rw [weight_split p ch pos.comp z.val nz 0 (zero_phase p ch pos z.val z.property),
    alpha_back p br (n.inK z)] <;> rfl

/-- Both summands are linear in z. The slot j belongs to the same block
    for every direction. There is no use of the older coincident-row shift. -/
def slotForm (σ : D U Q →ₗ[F] Word 4) (m : Label) (j : Fin 73) :
    Module.Dual F (D U Q) :=
  (atU (U:=Q) j).comp (D U Q).subtype + (lin m).comp σ

theorem slot_apply (σ : D U Q →ₗ[F] Word 4) (m : Label) (j : Fin 73) (z : D U Q) :
    slotForm σ m j z = z.val.val.val j + lin m (σ z) := rfl

def physicalCount (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (σ : D U Q →ₗ[F] Word 4) (z : D U Q) (i : Fin 7) : ℕ :=
  ((sitesOf ch G i).filter fun j => slotForm σ (oldLabel G (label7 i)) j z = 1).card

theorem count_bounds (p : Parent C U) (br : Bridge pos ch P v h o M)
    (σ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) (i : Fin 7) :
    0 ≤ physicalCount ch (back P M o) σ z i ∧
    physicalCount ch (back P M o) σ z i ≤ smallSize i := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [← sites_card p br i]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem site_sum (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4)
    (σ : D U Q →ₗ[F] Word 4) (z : D U Q) (i : Fin 7) :
    (∑ j ∈ sitesOf ch G i, sign (slotForm σ (oldLabel G (label7 i)) j z)) =
      ((sitesOf ch G i).card : ℤ) - 2 * (physicalCount ch G σ z i : ℤ) := by
  have val (a : F) : sign a = 1 - 2 * (if a = 1 then 1 else 0 : ℤ) :=
    (by decide : ∀ t : F, sign t = 1 - 2 * (if t = 1 then 1 else 0 : ℤ)) a
  simp only [val, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole, physicalCount] <;> norm_num

/-- The character of the translation is evaluated with the OLD label. -/
theorem transported_hat (G : Word 4 ≃ᵃ[F] Word 4) (r : Word 4) (l : Label)
    (k : Label → ℤ) :
    hat (fun j => k (labelsBack (rowMap G r) j)) l =
      sign (lin (oldLabel G l) r) * hat k (oldLabel G l) := by
  let T := rowMap G r
  have ev (j : Label) : bit (oldLabel G l) (labelsBack T j) =
      bit l j + lin (oldLabel G l) r := by
    unfold bit
    rw [← lin_dot, ← lin_dot, labelsBack_word, show T (smallWord j) =
      G.linear (smallWord j) + r from rowMap_apply _ _ _, map_add, old_read]
  have corr (j : Label) : sign (bit l j) =
      sign (lin (oldLabel G l) r) * sign (bit (oldLabel G l) (labelsBack T j)) := by
    rw [ev, sign_add]
    exact (by decide : ∀ x y : F, sign x = sign y * (sign x * sign y)) _ _
  unfold hat
  rw [← (labelsBack T).sum_comp (fun j => k j * sign (bit (oldLabel G l) j)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [corr j]
  ring

theorem physical_spectral (p : Parent C U) (br : Bridge pos ch P v h o M)
    (n : Normalized fam P v h o M idx bD ρ γ σ)
    (z : D U pos.Q) (nz : z.val ≠ 0) (i : Fin 7) :
    spectral (qbit z.val.val.val) (readNat ch (back P M o) σ z) (label7 i) =
      16 * ((smallSize i : ℤ) - 2 * (physicalCount ch (back P M o) σ z i : ℤ)) := by
  let G := back P M o
  let m := oldLabel G (label7 i)
  let w (j : Label) : ℤ := 73 - 2 * (wt (z.val.val.val + (param ch.a j).val.val) : ℤ)
  have raw : hat w m = 16 * ∑ j ∈ sitesOf ch G i, sign (z.val.val.val j) :=
    walsh_index p ch z.val.val (labForm ch m) m (labForm_val ch m)
  have corr : sign (lin m (σ z)) * (16 * ∑ j ∈ sitesOf ch G i, sign (z.val.val.val j)) =
      16 * ∑ j ∈ sitesOf ch G i, sign (slotForm σ m j z) := by
    simp only [slot_apply, sign_add, ← Finset.sum_mul]
    ring
  have counted := site_sum ch (back P M o) σ z i
  rw [sites_card p br i] at counted
  have transport := transported_hat G (σ z) (label7 i) w
  change hat (fun j => w (labelsBack (rowMap G (σ z)) j)) (label7 i) =
    sign (lin m (σ z)) * hat w m at transport
  unfold spectral
  simp_rw [full_weight p br n z nz]
  exact transport.trans ((congrArg (fun a : ℤ => sign (lin m (σ z)) * a) raw).trans
    (corr.trans (congrArg (fun a : ℤ => 16 * a) counted)))

def alphaSign (pos : Position C U) (z : D U pos.Q) : ℤ :=
  if z.val = pos.f then 1 else -1

/-- At the three labels divisible by four, this is +4 at f and -4
    elsewhere. It is zero at the other four small labels. -/
theorem alpha_hat (p : Parent C U) (pos : Position C U) (z : D U pos.Q)
    (nz : z.val ≠ 0) (i : Fin 7) :
    Ahat (qbit z.val.val.val) 0 (label7 i) = 2 * halfA (alphaSign pos z) i := by
  have tab : ∀ (q : F) (j : Fin 7),
      Ahat q 0 (label7 j) = 2 * halfA (if q = 0 then 1 else -1) j := by decide +kernel
  have qf : qbit z.val.val.val = 0 ↔ z.val = pos.f := by
    rw [qzero p z.val.val, pos.zeroSet z.val z.property, or_iff_right nz]
  rw [tab]
  simp only [alphaSign, qf]

theorem spectral_expand (q : F) (k : Label → ℕ) (i : Fin 7) :
    spectral q k (label7 i) = -4 * Ahat q 0 (label7 i) -
      8 * hat (fun j => (k j : ℤ)) (label7 i) := by
  have zero : (∑ j, sign (bit (label7 i) j)) = 0 :=
    (by decide +kernel : ∀ t : Fin 7, (∑ j, sign (bit (label7 t) j)) = 0) i
  have shape (j : Label) : 73 - 2 * fullRow q k j =
      5 - 4 * alpha q 0 j - 8 * (k j : ℤ) := by unfold fullRow; ring
  unfold spectral Ahat hat
  simp_rw [shape]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, zero, mul_zero] <;>
    ring

theorem physical_nFour (p : Parent C U) (br : Bridge pos ch P v h o M)
    (n : Normalized fam P v h o M idx bD ρ γ σ)
    (z : D U pos.Q) (nz : z.val ≠ 0) (i : Fin 7) :
    nFour (readNat ch (back P M o) σ z) (alphaSign pos z) i =
      4 * (physicalCount ch (back P M o) σ z i : ℤ) := by
  have eq := physical_spectral p br n z nz i
  rw [spectral_expand, alpha_hat p pos z nz i] at eq
  change 2 * (smallSize i : ℤ) +
      hat (fun j => (readNat ch (back P M o) σ z j : ℤ)) (label7 i) +
      halfA (alphaSign pos z) i = _
  omega

theorem physical_counts (p : Parent C U) (br : Bridge pos ch P v h o M)
    (n : Normalized fam P v h o M idx bD ρ γ σ) (z : D U pos.Q) (nz : z.val ≠ 0) :
    smallCounts (readNat ch (back P M o) σ z) (alphaSign pos z) =
      some (List.ofFn (physicalCount ch (back P M o) σ z)) :=
  exact_counts _ _ _ (fun i => (count_bounds p br σ z i).2) (physical_nFour p br n z nz)

/-- The same bD gives the seven rows; index 1 is f and index 2 is e. -/
theorem indexed_counts (p : Parent C U) (br : Bridge pos ch P v h o M)
    (n : Normalized fam P v h o M idx bD ρ γ σ) (u : Fin 8) (hu : u ≠ 0) :
    smallCountsList (List.ofFn (readNat ch (back P M o) σ (bD (bits u.val))))
        (if u = 1 then 1 else -1) =
      some (List.ofFn (physicalCount ch (back P M o) σ (bD (bits u.val)))) := by
  have nz : (bD (bits u.val)).val ≠ 0 := by
    intro he
    have hx := bD.injective ((Subtype.ext he : bD (bits u.val) = 0).trans (map_zero bD).symm)
    exact hu ((by decide +kernel : ∀ j : Fin 8, (bits j.val : Word 3) = 0 → j = 0) u hx)
  have one : (bD (bits u.val)).val = pos.f ↔ u = 1 := by
    constructor
    · intro he
      have hx := bD.injective ((Subtype.ext he : bD (bits u.val) = fDir pos).trans
        n.original.first.symm)
      exact (by decide +kernel : ∀ j : Fin 8, (bits j.val : Word 3) = bits 1 → j = 1) u hx
    · intro he
      subst u
      exact congrArg Subtype.val n.original.first
  have eq := physical_counts p br n (bD (bits u.val)) nz
  simp only [alphaSign, one] at eq
  rw [list_of_row]
  exact eq

/-- No choice of a block or of a collection of bits inside the quantifier
    over z. The same physical sites and the same linear forms serve every row. -/
structure ColumnRows (fam : Family pos ch) (P : Placement pts) (v h o : Label)
    (M : Word 4 ≃ₗ[F] Word 4) (idx : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
    (ρ γ σ : D U pos.Q →ₗ[F] Word 4) : Prop where
  original : DiffRows fam P v h o M idx bD ρ γ σ
  sizes : ∀ i, (sitesOf ch (back P M o) i).card = smallSize i
  bounds : ∀ (z : D U pos.Q) i, 0 ≤ physicalCount ch (back P M o) σ z i ∧
    physicalCount ch (back P M o) σ z i ≤ smallSize i
  spectrum : ∀ z : D U pos.Q, z.val ≠ 0 → ∀ i,
    spectral (qbit z.val.val.val) (readNat ch (back P M o) σ z) (label7 i) =
      16 * ((smallSize i : ℤ) - 2 * (physicalCount ch (back P M o) σ z i : ℤ))
  formula : ∀ z : D U pos.Q, z.val ≠ 0 → ∀ i,
    nFour (readNat ch (back P M o) σ z) (alphaSign pos z) i =
      4 * (physicalCount ch (back P M o) σ z i : ℤ)
  counts : ∀ z : D U pos.Q, z.val ≠ 0 →
    smallCounts (readNat ch (back P M o) σ z) (alphaSign pos z) =
      some (List.ofFn (physicalCount ch (back P M o) σ z))
  indexed : ∀ u : Fin 8, u ≠ 0 →
    smallCountsList (List.ofFn (readNat ch (back P M o) σ (bD (bits u.val))))
        (if u = 1 then 1 else -1) =
      some (List.ofFn (physicalCount ch (back P M o) σ (bD (bits u.val))))

theorem columns_at (p : Parent C U) (br : Bridge pos ch P v h o M)
    (d : DiffRows fam P v h o M idx bD ρ γ σ) :
    ColumnRows fam P v h o M idx bD ρ γ σ :=
  ⟨d, sites_card p br, count_bounds p br σ, physical_spectral p br d.original,
    physical_nFour p br d.original, physical_counts p br d.original,
    indexed_counts p br d.original⟩

def WithColumns (fam : Family pos ch) (P : Placement pts) : Prop :=
  ∃ v h₀ b : Label, Five v ∧ smallWord v = P.L (smallWord 1) ∧
    smallWord h₀ = P.L (smallWord 2) ∧ smallWord b = P.b ∧ h₀ ≠ 0 ∧ h₀ ≠ v ∧
    placedK ch P = (plane v h₀ b).image smallWord ∧
    ∃ h ∈ directions v, ∃ o ∈ origins v h,
      plane v h₀ b = plane v h o ∧ plane v h o ∈ planes v ∧
      placedK ch P = ((lifted v h o).take 4).toFinset.image smallWord ∧
      (lifted v h o).Perm (List.finRange 16) ∧
      ∃ M : Word 4 ≃ₗ[F] Word 4, Bridge pos ch P v h o M ∧ Matches pos ch P v h o M ∧
        ∃ (newToOld : Fin 8 ≃ Fin 8) (bD : Word 3 ≃ₗ[F] D U pos.Q)
          (ρ γ σ : D U pos.Q →ₗ[F] Word 4), ColumnRows fam P v h o M newToOld bD ρ γ σ

theorem columns_of_diff (p : Parent C U) (fam : Family pos ch)
    (P : Placement pts) (rows : WithDiff fam P) : WithColumns fam P := by
  obtain ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,d⟩ := rows
  exact ⟨v,h₀,b,hv,hvL,hL,hb,hn,hd,actual,h,hh,o,ho,same,mem,headK,perm,M,br,mt,
    idx,bD,ρ,γ,σ,columns_at p br d⟩

theorem columns_of_leaf (cell : Intrinsic.Cell C U 34) (pos : Position C U)
    {nE nT : ℕ} (leaf : AtLeaf pos 4 nE nT) :
    ∃ (ch : Chart C U) (fam : Family pos ch),
      tally fam.tag .F = 4 ∧ tally fam.tag .E = nE ∧ tally fam.tag .T = nT ∧
      ∃ pts : Fin 8 → Word 4, PhysicalRow pos ch pts ∧ hits (affineEval pts) = 4 ∧
        SupportFacts pts ∧ ∃ P : Placement pts,
          (∀ y : Word 4, freq (place P.L P.b ∘ pts) y =
            mult ch pos.f.val (Example50.enumSmall.symm ((place P.L P.b).symm y))) ∧
          (∑ t, place P.L P.b (pts t)) = P.L (∑ t, pts t) ∧
          EightSums ch pts P ∧ WithColumns fam P := by
  obtain ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,rows⟩ :=
    diff_of_leaf cell pos leaf
  exact ⟨ch,fam,four,ne,nt,pts,row,h4,facts,P,counts,transport,sums,
    columns_of_diff (cell_iff.mp cell).1 fam P rows⟩

#check small_order
#check list_of_row
#check exact_counts
#check old_form
#check old_read
#check old_injective
#check linear_image
#check kills_iff
#check kills_old
#check old_small
#check sites_card
#check q_K
#check row_K
#check alpha_back
#check full_weight
#check slot_apply
#check count_bounds
#check site_sum
#check transported_hat
#check physical_spectral
#check alpha_hat
#check spectral_expand
#check physical_nFour
#check physical_counts
#check indexed_counts
#check columns_at
#check columns_of_diff
#check columns_of_leaf
#print axioms small_order
#print axioms list_of_row
#print axioms exact_counts
#print axioms old_form
#print axioms old_read
#print axioms old_injective
#print axioms linear_image
#print axioms kills_iff
#print axioms kills_old
#print axioms old_small
#print axioms sites_card
#print axioms q_K
#print axioms row_K
#print axioms alpha_back
#print axioms full_weight
#print axioms slot_apply
#print axioms count_bounds
#print axioms site_sum
#print axioms transported_hat
#print axioms physical_spectral
#print axioms alpha_hat
#print axioms spectral_expand
#print axioms physical_nFour
#print axioms physical_counts
#print axioms indexed_counts
#print axioms columns_at
#print axioms columns_of_diff
#print axioms columns_of_leaf

end
end Binary73.F4Columns75

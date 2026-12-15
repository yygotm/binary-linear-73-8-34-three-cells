import Binary73.F3Refine93

namespace Binary73.F3OrdinaryPool93
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F3Support93 F3Std93 F3Cover93 F3Bridge93
open F4Support64 (freq)
open F4Std65 (place place_apply place_linear)
open F4Cover67 (directions origins plane planes lifted chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Rows93 F3Phase93 F3Point93 F3Transport93
open F3Normalize93 F3Diff93 F3Columns93 F3EPairs93 F3SharedCols93 F3TypeOptions93 F3Refine93
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false




def decodeSeven (ns : List ℕ) : Option (Fin 7 → ℕ) :=
  if ns.length = 7 then some (fun i => (ns[i.val]?).getD 0) else none

theorem decode_bad (ns : List ℕ) (bad : ns.length ≠ 7) : decodeSeven ns = none := by
  rw [decodeSeven, if_neg bad]

theorem decode_ofFn (n : Fin 7 → ℕ) : decodeSeven (List.ofFn n) = some n := by
  have read : (fun i : Fin 7 => ((List.ofFn n)[i.val]?).getD 0) = n := by
    funext i
    rw [List.getElem?_ofFn, dif_pos i.isLt] <;> rfl
  rw [decodeSeven, if_pos (show (List.ofFn n).length = 7 by rw [List.length_ofFn]), read]

/-- Both the length and all entries are exact. -/
theorem decode_spec (ns : List ℕ) (n : Fin 7 → ℕ) :
    decodeSeven ns = some n ↔ ns = List.ofFn n := by
  constructor
  · intro hd
    by_cases h : ns.length = 7
    · have rep : ∀ m : ℕ, ns.length = m → ∃ g : Fin m → ℕ, List.ofFn g = ns := by
        intro m hm
        subst m
        exact ⟨fun i : Fin ns.length => ns[i.val], List.ofFn_getElem⟩
      obtain ⟨g,hg⟩ := rep 7 h
      rw [← hg, decode_ofFn] at hd
      exact hg.symm.trans (congrArg List.ofFn (Option.some.inj hd))
    · rw [decode_bad ns h] at hd
      contradiction
  · intro h
    rw [h, decode_ofFn]

def attachCounts (k : List ℕ) : Option RowData :=
  (smallCountsList k (-1)).bind fun ns =>
    (decodeSeven ns).map fun n => RowData.mk n k

theorem attach_bad (k : List ℕ) (bad : k.length ≠ 16) : attachCounts k = none := by
  rw [attachCounts, smallCountsList, if_neg bad] <;> rfl

def ordinaryPool (m : Fin 256) : List RowData :=
  (ordinary m).filterMap attachCounts

/-- Membership describes the pair, not just its first projection. -/
theorem mem_ordinaryPool (m : Fin 256) (w : RowData) :
    w ∈ ordinaryPool m ↔ w.values ∈ ordinary m ∧
      smallCountsList w.values (-1) = some (List.ofFn w.counts) := by
  unfold ordinaryPool
  constructor
  · intro h
    obtain ⟨k,hk,hw⟩ := List.mem_filterMap.mp h
    unfold attachCounts at hw
    obtain ⟨ns,hs,hm⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨n,hd,rfl⟩ := Option.map_eq_some_iff.mp hm
    rw [(decode_spec ns n).mp hd] at hs
    exact ⟨hk,hs⟩
  · rintro ⟨hk,hs⟩
    apply List.mem_filterMap.mpr
    refine ⟨w.values,hk,?_⟩
    unfold attachCounts
    exact Option.bind_eq_some_iff.mpr ⟨List.ofFn w.counts,hs,
      Option.map_eq_some_iff.mpr ⟨w.counts,decode_ofFn w.counts,rfl⟩⟩

/-- Slots t=0,1 (f,e) are never ordinary pools. -/
def poolsFor (mask : Fin 7 → Fin 256) : Pools :=
  fun t => if t ∈ ordinaryZ then ordinaryPool (mask t) else []

theorem pool_at (mask : Fin 7 → Fin 256) (t : Fin 7) (ht : t ∈ ordinaryZ) :
    poolsFor mask t = ordinaryPool (mask t) := by
  rw [poolsFor, if_pos ht]

theorem ordinary_index : ∀ t : Fin 7, t ∈ ordinaryZ → 3 ≤ t.succ.val := by decide +kernel

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}

/-- The mask at the same shifted direction as physicalRows. -/
def ordinaryMaskAt (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (bD : Word 3 ≃ₗ[F] D U pos.Q) (σ : D U pos.Q →ₗ[F] Word 4) (t : Fin 7) : Fin 256 :=
  rowMask fam idx σ (bD (bits t.succ.val))

/-- The same chain of reductions as in the case F=4. No new placement or shift. -/
theorem same_diff (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    DiffRows fam P v h o M idx bD ρ γ σ :=
  c.original.original.original.original

theorem values_member (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (t : Fin 7) (ht : t ∈ ordinaryZ) :
    (physicalRows c t).values ∈ ordinary (ordinaryMaskAt fam idx bD σ t) :=
  ((same_diff c).indexed t.succ (ordinary_index t ht)).member

theorem pair_member (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (t : Fin 7) (ht : t ∈ ordinaryZ) :
    physicalRows c t ∈ poolsFor (ordinaryMaskAt fam idx bD σ) t := by
  rw [pool_at _ t ht, mem_ordinaryPool]
  exact ⟨values_member c t ht, physical_indexed c t ht⟩

theorem ordinary_includes (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    IncludesReads c (poolsFor (ordinaryMaskAt fam idx bD σ)) :=
  (includes_iff c _).mpr (pair_member c)

/- Read the five phase masks in a fixed order.
   The same normalized linear shift σ is used in all directions. -/

theorem decode_row_bit (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (σ : D U pos.Q →ₗ[F] Word 4) (z : D U pos.Q) (j : Fin 8) :
    (bits (rowMask fam idx σ z).val : Word 8) j = newPoint fam idx σ j z :=
  congrFun (cube.apply_symm_apply (truth fam idx σ z)) j

theorem rowMask_add (fam : Family pos ch) (idx : Fin 8 ≃ Fin 8)
    (σ : D U pos.Q →ₗ[F] Word 4) (z w : D U pos.Q) :
    rowMask fam idx σ (z+w) = rowMask fam idx σ z ^^^ rowMask fam idx σ w := by
  apply cube.injective
  rw [cube_xor]
  funext j
  exact (decode_row_bit fam idx σ (z+w) j).trans
    (by rw [map_add, ← decode_row_bit fam idx σ z j, ← decode_row_bit fam idx σ w j] <;> rfl)

theorem split_bits3 : ∀ u : Fin 8,
    (bits u.val : Word 3) =
      (bits u.val : Word 3) 0 • (bits 1 : Word 3) +
      (bits u.val : Word 3) 1 • (bits 2 : Word 3) +
      (bits u.val : Word 3) 2 • (bits 4 : Word 3) := by decide +kernel

/-- For each bit j, the three coefficients are the bits of the direction u.
    The three truth tables on the right are normalized A, B and C. -/
theorem normalized_bit (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (t : Fin 7) (j : Fin 8) :
    (bits (ordinaryMaskAt fam idx bD σ t).val : Word 8) j =
      (bits t.succ.val : Word 3) 0 * truth fam idx σ (fDir pos) j +
      (bits t.succ.val : Word 3) 1 * truth fam idx σ (eDir pos) j +
      (bits t.succ.val : Word 3) 2 * truth fam idx σ (bD (bits 4)) j := by
  have s := (same_diff c).original.original
  rw [ordinaryMaskAt, decode_row_bit]
  conv_lhs => rw [split_bits3 t.succ]
  simp only [map_add, map_smul, s.first, s.second, smul_eq_mul, truth]

def fiveMasks (a b c : Fin 256) : List (Fin 256) :=
  [a ^^^ b, c, a ^^^ c, b ^^^ c, (a ^^^ b) ^^^ c]

theorem ordinary_masks (c : OptionRows fam P v h o M idx bD ρ γ σ) :
    ordinaryZ.map (ordinaryMaskAt fam idx bD σ) =
      fiveMasks (rowMask fam idx σ (fDir pos)) (rowMask fam idx σ (eDir pos))
        (rowMask fam idx σ (bD (bits 4))) := by
  have s := (same_diff c).original.original
  have d3 : (bits 3 : Word 3) = bits 1 + bits 2 := by decide
  have d5 : (bits 5 : Word 3) = bits 1 + bits 4 := by decide
  have d6 : (bits 6 : Word 3) = bits 2 + bits 4 := by decide
  have d7 : (bits 7 : Word 3) = bits 1 + bits 2 + bits 4 := by decide
  change [rowMask fam idx σ (bD (bits 3)), rowMask fam idx σ (bD (bits 4)),
    rowMask fam idx σ (bD (bits 5)), rowMask fam idx σ (bD (bits 6)),
    rowMask fam idx σ (bD (bits 7))] = _
  simp only [d3, d5, d6, d7, map_add, rowMask_add, s.first, s.second, fiveMasks]


#check pair_member
#check ordinary_masks
#print axioms pair_member
#print axioms ordinary_masks

end
end Binary73.F3OrdinaryPool93

import Binary73.F3Test94

namespace Binary73.F3T4
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

theorem apply_table (ok : All314) {k : List ℕ} {b d : Fin 256} {nf : Fin 7 → ℕ}
    (hk : k ∈ f_rows) (hb : b ∈ masksBC) (hd : d ∈ masksBC)
    (hn : smallCountsList k 1 = some (List.ofFn nf)) :
    checkKey k nf (phaseA k) b d (phaseStrong k) = true := by
  obtain ⟨r,hr⟩ := exists_index distinct_rows (List.mem_dedup.mpr hk)
  obtain ⟨u,hu⟩ := exists_index masksBC_length hb
  obtain ⟨w,hw⟩ := exists_index masksBC_length hd
  have pass : runKey (atK r) (atMask u) (atMask w) (atRow r) = true := ok r u w
  change atK r = k at hr
  change atMask u = b at hu
  change atMask w = d at hw
  rw [row_link,hr,hu,hw] at pass
  unfold keyOf at pass
  rw [hn] at pass
  change runList k b d (List.ofFn nf) (phaseA k) (phaseStrong k) = true at pass
  unfold runList at pass
  rw [decode_ofFn] at pass
  exact pass

theorem picked {α : Type} (xs : List α) (test : α → Bool) (x : α)
    (pass : xs.all test = true) (hx : x ∈ xs) : test x = true :=
  List.all_eq_true.mp pass x hx

set_option backward.isDefEq.respectTransparency true in
theorem trial_kept {kf ke : List ℕ} {nf ns : Fin 7 → ℕ} {a b d strong t : Fin 256}
    {s : Fin 8 → ℤ} (ok : checkTrial kf nf a b d strong ns s t = true)
    (trial : tryTau b strong s t = some ke) :
    Entry.mk kf (List.ofFn nf) a strong b d (List.ofFn ns) t ke ∈ survivors := by
  unfold checkTrial at ok
  rw [trial] at ok
  exact of_decide_eq_true ok

set_option backward.isDefEq.respectTransparency true in
theorem pair_kept {kf ke : List ℕ} {nf ns : Fin 7 → ℕ} {a b d strong t : Fin 256}
    {s : Fin 8 → ℤ} (ok : checkPair kf nf a b d strong ns = true)
    (pairs : pairSums ns = some s) (ht : t ∈ fourMasks strong)
    (trial : tryTau b strong s t = some ke) :
    Entry.mk kf (List.ofFn nf) a strong b d (List.ofFn ns) t ke ∈ survivors := by
  have h : (fourMasks strong).all (checkTrial kf nf a b d strong ns s) = true := by
    unfold checkPair at ok
    rw [pairs] at ok
    exact ok
  exact trial_kept (picked _ (checkTrial kf nf a b d strong ns s) t h ht) trial

theorem key_kept {kf ke : List ℕ} {nf ns : Fin 7 → ℕ} {a b d strong t : Fin 256}
    {s : Fin 8 → ℤ} (ok : checkKey kf nf a b d strong = true)
    (live : emptySlot (domainBits nf (maskAt a b d)) ≠ true)
    (mem : ns ∈ eVectors (domainBits nf (maskAt a b d)))
    (pairs : pairSums ns = some s) (ht : t ∈ fourMasks strong)
    (trial : tryTau b strong s t = some ke) :
    Entry.mk kf (List.ofFn nf) a strong b d (List.ofFn ns) t ke ∈ survivors := by
  unfold checkKey at ok
  have pass := (Bool.or_eq_true_iff.mp ok).resolve_left live
  exact pair_kept (picked _ (checkPair kf nf a b d strong) ns pass mem) pairs ht trial

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}


def realEntry (c : OptionRows fam P v h o M idx bD ρ γ σ) : Entry :=
  ⟨(physicalRows c 0).values,List.ofFn (physicalRows c 0).counts,
    phaseA (physicalRows c 0).values,tagMask fam.tag idx .F,
    rowMask fam idx σ (eDir pos),rowMask fam idx σ (bD (bits 4)),
    List.ofFn (physicalRows c 1).counts,tagMask fam.tag idx .T,(physicalRows c 1).values⟩

/-- The strong bits, tau, seven counts and sixteen e entries are those
    of the very same physical solution. No choice of another row. -/
theorem real_kept (ok : All314) (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (mt : Matches pos ch P v h o M) (nt : tally fam.tag .T = 4) :
    realEntry c ∈ survivors := by
  have hb : rowMask fam idx σ (eDir pos) ∈ masksBC :=
    (mem_masksBC _).mpr (same_diff c).original.validB
  have hd : rowMask fam idx σ (bD (bits 4)) ∈ masksBC :=
    (mem_masksBC _).mpr (same_diff c).original.validC
  have chk := apply_table ok (f_generated c mt) hb hd (f_indexed c)
  rw [f_strong c] at chk
  have ht := four_cover _ _ ((tag_count fam.tag idx .T).trans nt) (tags_apart fam.tag idx)
  obtain ⟨live,mem⟩ := F3T5.keep_actual c
  unfold realEntry
  rw [counts_e c,values_e c]
  exact key_kept chk live mem (same_e c).pairs ht (e_trial c)

/-- Preserve all seven profile witnesses, including the five ordinary
    rows. Membership refers to one c, not just an e spectrum. -/
structure Retained (c : OptionRows fam P v h o M idx bD ρ γ σ) : Prop where
  listed : realEntry c ∈ survivors
  columns : ∃ r : Picks,
    (∀ i, (typeOptions (smallSize i)).get (r i) = actualProfile ch (back P M o) bD σ i) ∧
    ∀ t, Agrees r t (physicalRows c t)
  ordinaryRows : ∀ t ∈ ordinaryZ,
    physicalRows c t ∈ poolsFor (maskAt (realEntry c).a (realEntry c).b (realEntry c).d) t
  changed : ∃ i : Fin 8, (∀ t, fam.tag (idx t) = .E ↔ t = i) ∧
    ∀ x, numer (eSignal (realEntry c).b (realEntry c).strong (realEntry c).tau) x / 4 =
      numer (baseline (realEntry c).b (realEntry c).strong) x / 4 +
        2 * maskSigns (realEntry c).b i * FZero.chi x i

theorem retain (ok : All314) (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (mt : Matches pos ch P v h o M) (ne : tally fam.tag .E = 1) (nt : tally fam.tag .T = 4) :
    Retained c := by
  refine ⟨real_kept ok c mt nt,fixed_picks c,?_,?_⟩
  · intro t ht
    have h := actual_pools c
    rw [show poolsFor (maskAt (realEntry c).a (realEntry c).b (realEntry c).d) =
        poolsFor (ordinaryMaskAt fam idx bD σ) from h]
    exact pair_member c t ht
  · obtain ⟨i,hi⟩ := unique_E fam.tag idx ne
    exact ⟨i,hi,change_difference fam.tag idx (realEntry c).b i hi⟩

#check apply_table
#check picked
#check trial_kept
#check pair_kept
#check key_kept
#check real_kept
#check retain
#print axioms apply_table
#print axioms picked
#print axioms trial_kept
#print axioms pair_kept
#print axioms key_kept
#print axioms real_kept
#print axioms retain

end
end Binary73.F3T4

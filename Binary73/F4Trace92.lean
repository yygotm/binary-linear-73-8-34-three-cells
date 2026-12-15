import Binary73.F4Check92

namespace Binary73.F4T0
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 F4Hits63 F4Support64 F4Std65
open F4Sum66 F4Cover67 F4Bridge68 F4Rows69 F4Phase70 F4Point71 F4Transport72
open F4Normalize73 F4Diff74 F4Columns75 F4EPairs76 F4SharedCols77 F4TypeOptions78
open F4Refine79 F4OrdinaryPool80 F4ERows81 F4ERefine82 F4Outer83
open Coincident52 (rad nZero qrad card_rad rad_weight_sum dir dir_inj dir_xor)
open Leaf62056 (k pairPi pairTerm tau tauTerm pi_identity)
open scoped BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F4Blocks84 F4Gate86 F4Scale86 F4Cache87 F4Reps87

open F4T1 (Ix plus low Frame weightAt Box Holds least least_le lowW lowW_le
  shape translate_sum joint_cut demand demand_le bonus radCost cost_le
  narrowBox not_violates violates peak
  Trace trace_of_extracted makeFrame boxFor leader_values guarded_all_at)
open F4T2 (cut mixed_pair spread spread_ge floorSum floor_le highW)

theorem listed_check (ok : AllZero) {x : OuterInput} (hx : x ∈ inputs)
    {nf : Fin 7 → ℕ} (hn : fCounts x.k = some nf)
    (ha : countBits 8 (phaseA x.k).val % 2 = 0) :
    ∃ r ∈ reps, rowK r = x.k ∧ checkKey r x.k nf (phaseA x.k) x.bMask x.cMask
        (phaseStrong x.k) = true := by
  obtain ⟨⟨r,b,d⟩,eq⟩ := address_cover hx
  have kr : rowK r = x.k := congrArg OuterInput.k eq
  have br : atMask b = x.bMask := congrArg OuterInput.bMask eq
  have dr : atMask d = x.cMask := congrArg OuterInput.cMask eq
  have g : actual r = Gate.ready (List.ofFn nf) (phaseA x.k) (phaseStrong x.k) := by
    simp only [actual,kr,gateOf,hn,if_pos ha]
  have alive : live (actual r) = true := by rw [g] <;> rfl
  obtain ⟨mem,same⟩ := represent r alive
  have kl := (leader_values r (by rw [← actual_table]; exact alive)).trans kr
  refine ⟨leader r,mem,kl,?_⟩
  have h := ok (leader r) mem b d
  rw [checkAt,← actual_table,← same,g,kl,br,dr] at h
  simpa only [checkGate,decode_ofFn] using h

set_option backward.isDefEq.respectTransparency true in
theorem pair_box (r : Fin 140) (kf ke : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong : Fin 256) (ds ns : Fin 7 → ℕ) (s : Fin 8 → ℤ)
    (ok : checkPair r kf mask b strong ds ns = true)
    (pairs : pairSums ns = some s) (trial : tryTau b strong s 0 = some ke) :
    zeroBox r kf ke (narrowBox kf ke ds ns mask) = true := by
  have p : checkPair r kf mask b strong ds ns = tryZero r kf mask b strong ds ns s := by
    unfold checkPair
    rw [pairs] <;> rfl
  have q : tryZero r kf mask b strong ds ns s =
      zeroBox r kf ke (narrowBox kf ke ds ns mask) := by
    unfold tryZero
    rw [trial] <;> rfl
  exact Eq.trans q.symm (Eq.trans p.symm ok)

/-- Specialize the logic to a domain supplied as a parameter. -/
theorem domain_pair (r : Fin 140) (kf : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong : Fin 256) (ds ns : Fin 7 → ℕ)
    (ok : (emptySlot ds || (eVectors ds).all (checkPair r kf mask b strong ds)) = true)
    (kept : emptySlot ds ≠ true ∧ ns ∈ eVectors ds) :
    checkPair r kf mask b strong ds ns = true :=
  guarded_all_at (emptySlot ds) (eVectors ds) (checkPair r kf mask b strong ds) ns ok kept

/-- Plug in the projection once. Use the two conclusions of vector_kept
    together, with the same ns, before any reference to OuterInput. -/
theorem key_pair (r : Fin 140) (kf : List ℕ) (nf ns : Fin 7 → ℕ)
    (a b d strong : Fin 256) (G : Domains)
    (ok : checkKey r kf nf a b d strong = true)
    (sweep : refineFuel (poolsFor (maskAt a b d)) 1 (startF nf) = some G)
    (vec : ns ∈ vectors G) :
    checkPair r kf (maskAt a b d) b strong (domainBits nf (maskAt a b d)) ns = true :=
  domain_pair r kf (maskAt a b d) b strong (domainBits nf (maskAt a b d)) ns ok
    (vector_kept (nf := nf) (mask := maskAt a b d) (G := G) (ns := ns) sweep vec)

/-- Only the first row changes spelling. In particular the direction mask
    and the domain computed from the original key remain literally fixed. -/
theorem transport_box (r : Fin 140) (kf kf' ke : List ℕ) (ds ns : Fin 7 → ℕ)
    (mask : Fin 7 → Fin 256) (eq : kf = kf')
    (ok : zeroBox r kf ke (narrowBox kf ke ds ns mask) = true) :
    zeroBox r kf' ke (narrowBox kf' ke ds ns mask) = true := by
  subst kf'
  exact ok

/-- This implication has no input from the numerical probe. The shift,
    row and type counts in the last premise are precisely those tested. -/
theorem checked_pair {rs : Rows} {x : OuterInput} {r : Fin 140}
    {G : Domains} {s : Fin 8 → ℤ} {strong : Fin 256}
    (fk : x.k = (rs 0).values)
    (ok : checkKey r x.k (rs 0).counts (phaseA x.k) x.bMask x.cMask strong = true)
    (sweep : refineFuel (poolsFor (maskAt (phaseA x.k) x.bMask x.cMask)) 1
      (startF (rs 0).counts) = some G)
    (vec : (rs 1).counts ∈ vectors G)
    (pairs : pairSums (rs 1).counts = some s)
    (trial : tryTau x.bMask strong s 0 = some (rs 1).values) :
    zeroBox r (rs 0).values (rs 1).values (boxFor x rs) = true := by
  have picked := key_pair r x.k (rs 0).counts (rs 1).counts
    (phaseA x.k) x.bMask x.cMask strong G ok sweep vec
  have tested := pair_box r x.k (rs 1).values (maskAt (phaseA x.k) x.bMask x.cMask)
    x.bMask strong (domainBits (rs 0).counts (maskAt (phaseA x.k) x.bMask x.cMask))
    (rs 1).counts s picked pairs trial
  have finalBox : zeroBox r (rs 0).values (rs 1).values (boxFor x rs) = true :=
    transport_box r x.k (rs 0).values (rs 1).values
      (domainBits (rs 0).counts (maskAt (phaseA x.k) x.bMask x.cMask))
      (rs 1).counts (maskAt (phaseA x.k) x.bMask x.cMask) fk tested
  exact finalBox

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}


theorem physical_issue (ok : AllZero) (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (entry : EEntry c) (ready : OuterReady c 0)
    (z : tagMask fam.tag idx .T = 0)
    {W : Frame pos ch (physicalRows c)} (tr : Trace c W) :
    ∃ r, zeroBox r (physicalRows c 0).values (physicalRows c 1).values
      (boxFor (actualInput c) (physicalRows c)) = true := by
  obtain ⟨r,_,_,h⟩ := listed_check ok ready.listed ready.nf ready.evenA
  obtain ⟨_,G,_,_,_,_,sw,vec,_⟩ := tr.columns
  have strong : phaseStrong (actualInput c).k = tagMask fam.tag idx .F := ready.strong
  rw [strong] at h
  rw [← actual_pools c] at sw
  have pairs : pairSums (physicalRows c 1).counts = some (sums (eK c)) := by
    rw [entry.realCounts]; exact entry.pairInput
  have trial := zero_trial c entry z
  exact ⟨r,checked_pair (rs := physicalRows c) (x := actualInput c) rfl h sw vec
    pairs trial⟩

theorem excludes_of_checks (ok : AllZero) (heavy : Heavy71)
    (cell : Intrinsic.Cell C U 34) (pos : Position C U) : ¬ AtLeaf pos 4 4 0 := by
  intro leaf
  obtain ⟨ch,fam,pts,P,v,h,o,M,idx,bD,ρ,γ,σ,c,W,z,entry,ready,tr⟩ :=
    zero_of_leaf heavy cell pos leaf
  obtain ⟨r,cert⟩ := physical_issue ok c entry ready z tr
  exact reject_zero heavy (cell_iff.mp cell).1 W tr.held r cert

#check listed_check
#check pair_box
#check domain_pair
#check key_pair
#check transport_box
#check checked_pair
#check physical_issue
#check excludes_of_checks
#print axioms listed_check
#print axioms pair_box
#print axioms domain_pair
#print axioms key_pair
#print axioms transport_box
#print axioms checked_pair
#print axioms physical_issue
#print axioms excludes_of_checks

end
end Binary73.F4T0

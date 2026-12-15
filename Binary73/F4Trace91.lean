import Binary73.F4Check91

namespace Binary73.F4T2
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
  boxOK issue reject_issued narrowBox readPartner not_violates
  Trace trace_of_extracted makeFrame boxFor leader_values list_pick89 guarded_all_at)

theorem listed_check (ok : AllDouble) {x : OuterInput} (hx : x ∈ inputs)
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
/-- Eliminate the two option guards at an abstract profile and mask.
    In particular the test does not compute any physical row here. -/
theorem pair_box (r : Fin 140) (kf ke : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong t : Fin 256) (ds ns : Fin 7 → ℕ) (s : Fin 8 → ℤ)
    (ok : checkPair r kf mask b strong ds ns = true)
    (pairs : pairSums ns = some s) (two : countBits 8 t.val = 2)
    (trial : tryTau b strong s t = some ke) :
    testBox r kf ke (narrowBox kf ke ds ns mask) = true := by
  let accept (row : List ℕ) : Bool :=
    testBox r kf row (narrowBox kf row ds ns mask)
  let inner (u : Fin 8 → ℤ) (i : Fin 256) : Bool :=
    match tryTau b strong u i with
    | none => true
    | some row => accept row
  have pickS : checkPair r kf mask b strong ds ns = doubleT.all (inner s) := by
    unfold checkPair
    rw [pairs] <;> rfl
  have allOK : doubleT.all (inner s) = true := Eq.trans pickS.symm ok
  have atT : inner s t = true := list_pick89 doubleT (inner s) t allOK ((double_cover t).mp two)
  have pickT : inner s t = accept ke := by
    dsimp only [inner]
    rw [trial] <;> rfl
  exact Eq.trans pickT.symm atT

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
    (ok : testBox r kf ke (narrowBox kf ke ds ns mask) = true) :
    testBox r kf' ke (narrowBox kf' ke ds ns mask) = true := by
  subst kf'
  exact ok

/-- This implication has no input from the numerical probe. The shift,
    row and type counts in the last premise are precisely those tested. -/
theorem checked_pair {rs : Rows} {x : OuterInput} {r : Fin 140}
    {G : Domains} {s : Fin 8 → ℤ} {t strong : Fin 256}
    (fk : x.k = (rs 0).values)
    (ok : checkKey r x.k (rs 0).counts (phaseA x.k) x.bMask x.cMask strong = true)
    (sweep : refineFuel (poolsFor (maskAt (phaseA x.k) x.bMask x.cMask)) 1
      (startF (rs 0).counts) = some G)
    (vec : (rs 1).counts ∈ vectors G)
    (pairs : pairSums (rs 1).counts = some s)
    (two : countBits 8 t.val = 2)
    (trial : tryTau x.bMask strong s t = some (rs 1).values) :
    testBox r (rs 0).values (rs 1).values (boxFor x rs) = true := by
  have picked := key_pair r x.k (rs 0).counts (rs 1).counts
    (phaseA x.k) x.bMask x.cMask strong G ok sweep vec
  have tested := pair_box r x.k (rs 1).values (maskAt (phaseA x.k) x.bMask x.cMask)
    x.bMask strong t (domainBits (rs 0).counts (maskAt (phaseA x.k) x.bMask x.cMask))
    (rs 1).counts s picked pairs two trial
  have finalBox : testBox r (rs 0).values (rs 1).values (boxFor x rs) = true :=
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


theorem physical_issue (ok : AllDouble) (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (entry : EEntry c) (ready : OuterReady c 2)
    (two : countBits 8 (tagMask fam.tag idx .T).val = 2)
    {W : Frame pos ch (physicalRows c)} (tr : Trace c W) :
    ∃ r, testBox r (physicalRows c 0).values (physicalRows c 1).values
      (boxFor (actualInput c) (physicalRows c)) = true := by
  obtain ⟨r,_,_,h⟩ := listed_check ok ready.listed ready.nf ready.evenA
  obtain ⟨_,G,_,_,_,_,sw,vec,_⟩ := tr.columns
  have strong : phaseStrong (actualInput c).k = tagMask fam.tag idx .F := ready.strong
  rw [strong] at h
  rw [← actual_pools c] at sw
  have pairs : pairSums (physicalRows c 1).counts = some (sums (eK c)) := by
    rw [entry.realCounts]; exact entry.pairInput
  have trial : tryTau (actualInput c).bMask (tagMask fam.tag idx .F) (sums (eK c))
      (tagMask fam.tag idx .T) = some (physicalRows c 1).values := by
    rw [entry.realValues]; exact e_trial c
  exact ⟨r,checked_pair (rs := physicalRows c) (x := actualInput c) rfl h sw vec
    pairs two trial⟩

theorem excludes_of_checks (ok : AllDouble) (heavy : Heavy71)
    (cell : Intrinsic.Cell C U 34) (pos : Position C U) : ¬ AtLeaf pos 4 2 2 := by
  intro leaf
  obtain ⟨ch,fam,_,_,_,pts,_,P,v,h,o,M,idx,bD,ρ,γ,σ,c,_,_,br,_,two,entry,ex,ready⟩ :=
    outer_of_leaf heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have tr := trace_of_extracted p br c entry ex
  obtain ⟨r,cert⟩ := physical_issue ok c entry ready two tr
  exact reject_test heavy p (makeFrame p br c) tr.held r cert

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
end Binary73.F4T2

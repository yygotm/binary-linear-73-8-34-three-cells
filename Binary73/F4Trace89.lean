import Binary73.F4Check89

namespace Binary73.F4T1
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

/-- Key coincidence alone would not justify replacing a physical row.
    Verify equality of all sixteen entries as well. -/
theorem leader_values : ∀ r : Fin 140, live (table r) = true → rowK (leader r) = rowK r := by
  decide +kernel

theorem listed_check (ok : AllChecked) {x : OuterInput} (hx : x ∈ inputs)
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

def boxFor (x : OuterInput) (rs : Rows) : Box :=
  let mask := maskAt (phaseA x.k) x.bMask x.cMask
  narrowBox (rs 0).values (rs 1).values (domainBits (rs 0).counts mask) (rs 1).counts mask

theorem list_pick89 {α : Type} (l : List α) (test : α → Bool) (a : α)
    (h : l.all test = true) (ha : a ∈ l) : test a = true :=
  List.all_eq_true.mp h a ha

set_option backward.isDefEq.respectTransparency true in
/-- Eliminate the two option guards at an abstract profile and mask.
    In particular the test does not compute any physical row here. -/
theorem pair_box (r : Fin 140) (kf ke : List ℕ) (mask : Fin 7 → Fin 256)
    (b strong t : Fin 256) (ds ns : Fin 7 → ℕ) (s : Fin 8 → ℤ)
    (ok : checkPair r kf mask b strong ds ns = true)
    (pairs : pairSums ns = some s) (one : countBits 8 t.val = 1)
    (trial : tryTau b strong s t = some ke) :
    boxOK r kf ke (narrowBox kf ke ds ns mask) = true := by
  let accept (row : List ℕ) : Bool :=
    boxOK r kf row (narrowBox kf row ds ns mask)
  let inner (u : Fin 8 → ℤ) (i : Fin 256) : Bool :=
    match tryTau b strong u i with
    | none => true
    | some row => accept row
  have pickS : checkPair r kf mask b strong ds ns = singleT.all (inner s) := by
    unfold checkPair
    rw [pairs] <;> rfl
  have allOK : singleT.all (inner s) = true := Eq.trans pickS.symm ok
  have atT : inner s t = true := list_pick89 singleT (inner s) t allOK (single_cover t one)
  have pickT : inner s t = accept ke := by
    dsimp only [inner]
    rw [trial] <;> rfl
  exact Eq.trans pickT.symm atT

/-- Keep both arguments of Boolean disjunction opaque to elaboration:
    neither the list nor its predicate has a definition in this proof. -/
theorem guarded_all_at {α : Type} (skipFlag : Bool) (xs : List α) (test : α → Bool)
    (a : α) (ok : (skipFlag || xs.all test) = true)
    (kept : skipFlag ≠ true ∧ a ∈ xs) : test a = true := by
  have disj : skipFlag = true ∨ xs.all test = true := Bool.or_eq_true_iff.mp ok
  have passed : xs.all test = true := Or.resolve_left disj kept.1
  exact List.all_eq_true.mp passed a kept.2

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
    (ok : boxOK r kf ke (narrowBox kf ke ds ns mask) = true) :
    boxOK r kf' ke (narrowBox kf' ke ds ns mask) = true := by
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
    (one : countBits 8 t.val = 1)
    (trial : tryTau x.bMask strong s t = some (rs 1).values)
    (hb : Holds (boxFor x rs) rs) :
    issued (rs 0).values (rs 1).values (boxFor x rs) := by
  have picked := key_pair r x.k (rs 0).counts (rs 1).counts
    (phaseA x.k) x.bMask x.cMask strong G ok sweep vec
  have tested := pair_box r x.k (rs 1).values (maskAt (phaseA x.k) x.bMask x.cMask)
    x.bMask strong t (domainBits (rs 0).counts (maskAt (phaseA x.k) x.bMask x.cMask))
    (rs 1).counts s picked pairs one trial
  have finalBox : boxOK r (rs 0).values (rs 1).values (boxFor x rs) = true :=
    transport_box r x.k (rs 0).values (rs 1).values
      (domainBits (rs 0).counts (maskAt (phaseA x.k) x.bMask x.cMask))
      (rs 1).counts (maskAt (phaseA x.k) x.bMask x.cMask) fk tested
  exact issue (r := r) (kf := (rs 0).values) (ke := (rs 1).values)
    (box := boxFor x rs) (rs := rs) hb finalBox

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}


/-- The same original frame, seven profiles and two domains. A physical
    input satisfies this before any finite rejection, for any T. -/
structure Trace (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (W : Frame pos ch (physicalRows c)) : Prop where
  peakWt : IsGreatest (Set.range (fun u : U => (wt (pos.f.val + u.val).val : ℤ)))
    (peak (physicalRows c 0).values)
  radical : ∃ s : Fin 7, (shape s).image W.word = rad C
  held : Holds (boxFor (actualInput c) (physicalRows c)) (physicalRows c)
  columns : ∃ (r : Picks) (G H : Domains),
    (∀ t, Agrees r t (physicalRows c t)) ∧ Keeps G r ∧ Keeps H r ∧
    refineFuel (poolsFor (ordinaryMaskAt fam idx bD σ)) 1
      (startF (physicalRows c 0).counts) = some G ∧
    (physicalRows c 1).counts ∈ vectors G ∧
    Candidate.mk G (eN c) H (tagMask fam.tag idx .T) (List.ofFn (eK c)) ∈
      runInput 1 0 (actualInput c)

theorem trace_of_extracted (p : Parent C U) (br : Bridge pos ch P v h o M)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (entry : EEntry c) (ex : Extracted c) :
    Trace c (makeFrame p br c) := by
  obtain ⟨r,agree,run⟩ := ex
  obtain ⟨G,sw,kg,_,_,vec,_,_,nextPass⟩ := run 1
  obtain ⟨H,_,kh,_,member⟩ := nextPass 0
  refine ⟨peak_exact (makeFrame p br c),one_shape p (makeFrame p br c),?_,r,G,H,agree,kg,kh,sw,?_,?_⟩
  · unfold boxFor
    apply narrow_holds agree
    intro t ht
    rw [actual_pools c]
    exact pair_member c t ht
  · rw [entry.realCounts]; exact vec
  · rw [actual_run c]; exact member

theorem physical_issue (ok : AllChecked) (c : OptionRows fam P v h o M idx bD ρ γ σ)
    (entry : EEntry c) (ready : OuterReady c 1)
    (one : countBits 8 (tagMask fam.tag idx .T).val = 1)
    {W : Frame pos ch (physicalRows c)} (tr : Trace c W) :
    issued (physicalRows c 0).values (physicalRows c 1).values
      (boxFor (actualInput c) (physicalRows c)) := by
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
  exact checked_pair (rs := physicalRows c) (x := actualInput c) rfl h sw vec
    pairs one trial tr.held

/-- The maximum is of the genuine coset. The 52 certificate uses x=y. -/
theorem peak_cases {rs : Rows} {box : Box}
    (cert : issued (rs 0).values (rs 1).values box) :
    peak (rs 0).values = 50 ∨ (peak (rs 0).values = 52 ∧
      ∃ a : Label, weightAt 1 (rs 0).values a = 52 ∧
        violates box (1,a) (1,a) 52 52 = true) := by
  obtain ⟨a,y,ha,dis,_,test⟩ := cert
  rcases dis with h50 | ⟨h52,rfl⟩
  · exact .inl h50
  · refine .inr ⟨h52,a,ha.trans h52,?_⟩
    have yval : readPartner (rs 0).values (rs 1).values (1,a) = 52 := ha.trans h52
    rw [h52,yval] at test
    exact test

theorem only_fifty {rs : Rows} {box : Box} (heavy : Heavy71) (p : Parent C U)
    (W : Frame pos ch rs) (hb : Holds box rs)
    (cert : issued (rs 0).values (rs 1).values box) : peak (rs 0).values = 50 := by
  rcases peak_cases (rs := rs) cert with h | ⟨_,a,ha,bad⟩
  · exact h
  · have w : (wt (W.word (1,a)).val : ℤ) = 52 := (W.readW 1 a).trans ha
    have no := not_violates heavy p W hb (1,a) (1,a) rfl (show (1 : Fin 8) ≠ 0 by decide)
    rw [w] at no
    exact False.elim (no bad)

theorem excludes_of_checks (ok : AllChecked) (heavy : Heavy71)
    (cell : Intrinsic.Cell C U 34) (pos : Position C U) : ¬ AtLeaf pos 4 3 1 := by
  intro leaf
  obtain ⟨ch,fam,_,_,_,pts,_,P,v,h,o,M,idx,bD,ρ,γ,σ,c,_,_,br,_,one,entry,ex,ready⟩ :=
    outer_of_leaf heavy cell pos leaf
  have p := (cell_iff.mp cell).1
  have tr := trace_of_extracted p br c entry ex
  have cert := physical_issue ok c entry ready one tr
  have fifty := only_fifty heavy p (makeFrame p br c) tr.held cert
  obtain ⟨a,y,ha,_,hy,bad⟩ := cert
  have main : peak (physicalRows c 0).values = 50 ∨
      (peak (physicalRows c 0).values = 52 ∧ y = (1,a)) := .inl fifty
  exact reject_issued heavy p (makeFrame p br c) tr.held ⟨a,y,ha,main,hy,bad⟩

#check leader_values
#check listed_check
#check list_pick89
#check pair_box
#check guarded_all_at
#check domain_pair
#check key_pair
#check transport_box
#check checked_pair
#check trace_of_extracted
#check physical_issue
#check peak_cases
#check only_fifty
#check excludes_of_checks
#print axioms leader_values
#print axioms listed_check
#print axioms list_pick89
#print axioms pair_box
#print axioms guarded_all_at
#print axioms domain_pair
#print axioms key_pair
#print axioms transport_box
#print axioms checked_pair
#print axioms trace_of_extracted
#print axioms physical_issue
#print axioms peak_cases
#print axioms only_fifty
#print axioms excludes_of_checks

end
end Binary73.F4T1

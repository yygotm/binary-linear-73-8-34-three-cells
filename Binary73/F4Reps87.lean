import Binary73.F4Cache87

namespace Binary73.F4Reps87
open F4Columns75 F4EPairs76 F4TypeOptions78 F4Refine79 F4OrdinaryPool80
open F4ERows81 F4ERefine82 F4Outer83 F4Blocks84 F4Gate86 F4Scale86 F4Seeds86 F4Cache87

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- The bit index is the same occurrence throughout. Directions 3..7
    correspond, in order, to the five masks at positions 2..6. -/
def domainBits (nf : Fin 7 → ℕ) (mask : Fin 7 → Fin 256) (i : Fin 7) : ℕ :=
  bucket i 0 (nf i) &&& dirBits i 2 (mask 2) &&& dirBits i 3 (mask 3) &&&
    dirBits i 4 (mask 4) &&& dirBits i 5 (mask 5) &&& dirBits i 6 (mask 6)

/-- Every vector from the actual first sweep has a witness bit at each
    small type. No converse, and no equality between the five chosen rows. -/
theorem vector_hit {nf : Fin 7 → ℕ} {mask : Fin 7 → Fin 256} {G : Domains}
    (hs : refineFuel (poolsFor mask) 1 (startF nf) = some G)
    {ns : Fin 7 → ℕ} (hv : ns ∈ vectors G) (i : Fin 7) :
    ∃ r : Slot i, (domainBits nf mask i).testBit r.val = true ∧
      (bucket i 1 (ns i)).testBit r.val = true := by
  obtain ⟨_,r,hr⟩ := (mem_eOptions G i (ns i)).mp ((mem_vectors G ns).mp hv i)
  obtain ⟨hg,he⟩ := Finset.mem_inter.mp hr
  rw [one_sweep] at hs
  obtain ⟨hf,ho⟩ := dirs_origin (poolsFor mask) ordinaryZ hs i r hg
  have fbit := bucket_hit i 0 (nf i) r ((mem_matchRegion (smallSize i) 0 (nf i) r).mp hf)
  have ebit := bucket_hit i 1 (ns i) r ((mem_matchRegion (smallSize i) 1 (ns i) r).mp he)
  have hit (t : Fin 7) (ht : t ∈ ordinaryZ) :
      (dirBits i t (mask t)).testBit r.val = true := by
    obtain ⟨w,hw,hm⟩ := ho t ht
    rw [pool_at mask t ht] at hw
    exact dir_hit i t (mask t) r hw ((mem_matchRegion (smallSize i) t (w.counts i) r).mp hm)
  refine ⟨r,?_,ebit⟩
  have h2 := hit 2 (by decide)
  have h3 := hit 3 (by decide)
  have h4 := hit 4 (by decide)
  have h5 := hit 5 (by decide)
  have h6 := hit 6 (by decide)
  simp [domainBits,Nat.testBit_and,fbit,h2,h3,h4,h5,h6]

def emptySlot (ds : Fin 7 → ℕ) : Bool :=
  (List.finRange 7).any fun i => decide (ds i = 0)

def eChoices (ds : Fin 7 → ℕ) (i : Fin 7) : List ℕ :=
  (List.range (smallSize i + 1)).filter fun n => decide ((ds i &&& bucket i 1 n) ≠ 0)

def eVectors (ds : Fin 7 → ℕ) : List (Fin 7 → ℕ) :=
  (tuples (List.ofFn (eChoices ds))).filterMap decodeSeven

theorem vector_kept {nf : Fin 7 → ℕ} {mask : Fin 7 → Fin 256} {G : Domains}
    (hs : refineFuel (poolsFor mask) 1 (startF nf) = some G)
    {ns : Fin 7 → ℕ} (hv : ns ∈ vectors G) :
    emptySlot (domainBits nf mask) ≠ true ∧ ns ∈ eVectors (domainBits nf mask) := by
  constructor
  · intro h
    unfold emptySlot at h
    obtain ⟨i,_,hz⟩ := List.any_eq_true.mp h
    obtain ⟨r,hit,_⟩ := vector_hit hs hv i
    rw [of_decide_eq_true hz] at hit
    simp at hit
  · unfold eVectors
    apply List.mem_filterMap.mpr
    refine ⟨List.ofFn ns,(tuples_iff _ ns).mpr ?_,decode_ofFn ns⟩
    intro i
    have le := ((mem_eOptions G i (ns i)).mp ((mem_vectors G ns).mp hv i)).1
    obtain ⟨r,h1,h2⟩ := vector_hit hs hv i
    have bit : (domainBits nf mask i &&& bucket i 1 (ns i)).testBit r.val = true := by
      rw [Nat.testBit_and,h1,h2] <;> rfl
    unfold eChoices
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le le),decide_eq_true ?_⟩
    intro hz
    rw [hz] at bit
    simp at bit

/-- Only tau of weight 3 or 4 disjoint from strong can violate outside34.
    tryTau uses exactly the original inversion and pair compatibility.
    Success of tryTau is left open even if the weight guard would fail. -/
def targets (strong : Fin 256) : List (Fin 256) :=
  (List.finRange 256).filter fun tau =>
    decide (countBits 8 tau.val = 3 ∨ countBits 8 tau.val = 4) &&
    decide (apart strong tau)

def safePair (b strong : Fin 256) (ns : Fin 7 → ℕ) : Bool :=
  match pairSums ns with
  | none => true
  | some s => (targets strong).all fun tau => decide (tryTau b strong s tau = none)

theorem safe_pair {b strong : Fin 256} {ns : Fin 7 → ℕ}
    (h : safePair b strong ns = true) : passPair b strong ns = true := by
  cases hs : pairSums ns with
  | none => simp only [passPair,hs]
  | some s =>
    simp only [safePair,hs] at h
    simp only [passPair,hs]
    apply List.all_eq_true.mpr
    intro w hw
    unfold eRows at hw
    have hp := (List.mem_filter.mp hw).1
    unfold preRows at hp
    obtain ⟨tau,_,hm⟩ := List.mem_filterMap.mp hp
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp hm
    have ha : apart strong tau := by
      by_contra no
      simp [tryTau,no] at hk
    have nohit (bad : countBits 8 tau.val = 3 ∨ countBits 8 tau.val = 4) : False := by
      have ht : tau ∈ targets strong := by
        unfold targets
        exact List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true bad,decide_eq_true ha⟩⟩
      have hnone := of_decide_eq_true (List.all_eq_true.mp h tau ht)
      rw [hk] at hnone
      contradiction
    exact decide_eq_true ⟨fun e => nohit (.inl e),fun e => nohit (.inr e)⟩

def testKey (nf : Fin 7 → ℕ) (a b d strong : Fin 256) : Bool :=
  let ds := domainBits nf (maskAt a b d)
  emptySlot ds || (eVectors ds).all (safePair b strong)

theorem key_sound {nf : Fin 7 → ℕ} {a b d strong : Fin 256}
    (ok : testKey nf a b d strong = true) {y : Candidate}
    (hy : y ∈ candidates nf (poolsFor (maskAt a b d)) b strong 1 0) :
    outside34 y := by
  cases hs : refineFuel (poolsFor (maskAt a b d)) 1 (startF nf) with
  | none => simp only [candidates,hs,List.not_mem_nil] at hy
  | some G =>
    simp only [candidates,hs] at hy
    obtain ⟨ns,hv,ha⟩ := List.mem_flatMap.mp hy
    obtain ⟨nonempty,member⟩ := vector_kept hs hv
    unfold testKey at ok
    have allSafe := (Bool.or_eq_true_iff.mp ok).resolve_left nonempty
    exact pair_sound (safe_pair (List.all_eq_true.mp allSafe ns member)) ha

def testGate (b d : Fin 256) : Gate → Bool
  | .noCounts | .oddA => true
  | .ready counts a strong =>
    match decodeSeven counts with
    | none => true
    | some nf => testKey nf a b d strong

theorem gate_sound (b d : Fin 256) (g : Gate) (ok : testGate b d g = true)
    {y : Candidate} (hy : y ∈ replay b d g) : outside34 y := by
  cases g with
  | noCounts => simp only [replay,List.not_mem_nil] at hy
  | oddA => simp only [replay,List.not_mem_nil] at hy
  | ready counts a strong =>
    cases hd : decodeSeven counts with
    | none => simp only [replay,hd,List.not_mem_nil] at hy
    | some nf =>
      simp only [replay,hd] at hy
      simp only [testGate,hd] at ok
      exact key_sound ok hy

def addressOK (x : Address) : Bool := testGate (atMask x.b) (atMask x.d) (table x.row)
def batchOK (part : List Address) : Bool := part.all addressOK

theorem address_sound (x : Address) (ok : addressOK x = true) : Clear x := by
  rcases x with ⟨r,b,d⟩
  intro y hy
  rw [run_row,actual_table] at hy
  exact gate_sound (atMask b) (atMask d) (table r) ok hy

theorem batch_sound {part : List Address} (ok : batchOK part = true) : BlockClear part := by
  intro x hx
  unfold batchOK at ok
  exact address_sound x (List.all_eq_true.mp ok x hx)

#check vector_hit
#check vector_kept
#check safe_pair
#check key_sound
#check gate_sound
#check address_sound
#check batch_sound
#print axioms vector_hit
#print axioms vector_kept
#print axioms safe_pair
#print axioms key_sound
#print axioms gate_sound
#print axioms address_sound
#print axioms batch_sound

end Binary73.F4Reps87

import Binary73.Columns52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def codePoints : List (Fin 8) → Nat
  | [] => 0
  | p::t => p.val * 8^t.length + codePoints t
noncomputable def readBit (z p : Fin 8) : Nat := (eval3 p z).val
noncomputable def numOn (z : Fin 8) (pts : List (Fin 8)) := (pts.map (readBit z)).sum
def unionBits (ns : List Nat) := ns.foldr Nat.lor 0
theorem union_mem (ns : List Nat) (x k : Nat) (hx : x∈ns) (hk : x.testBit k=true) :
    (unionBits ns).testBit k=true := by
  induction ns with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.mem_cons] at hx
    change (a ||| unionBits tl).testBit k=true
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact hx.elim (fun h => Or.inl (h ▸ hk)) (fun h => Or.inr (ih h))

-- The bit indexed by an *ordered* tuple is set if its evaluation count is
-- allowed. The same tuple index is intersected for all six directions.
noncomputable def domain : Nat → Fin 8 → Nat → Nat
  | 0, _, allowed => if allowed.testBit 0 then 1 else 0
  | n+1, z, allowed =>
    let off := domain n z allowed
    let on := domain n z (allowed >>> 1)
    unionBits ((List.finRange 8).map fun p =>
      (if readBit z p=0 then off else on) <<< (p.val*8^n))

theorem domain_sound (pts : List (Fin 8)) (z : Fin 8) (allowed : Nat)
    (h : allowed.testBit (numOn z pts)=true) :
    (domain pts.length z allowed).testBit (codePoints pts)=true := by
  induction pts generalizing allowed with
  | nil => change allowed.testBit 0=true at h; simp [domain,codePoints,h]
  | cons p tl ih =>
    change (unionBits _).testBit _=true
    apply union_mem _ _ _ (List.mem_map_of_mem (List.mem_finRange p))
    rw [Nat.testBit_shiftLeft]
    change (decide (p.val * 8^tl.length+codePoints tl≥p.val*8^tl.length) && _)=true
    simp only [Nat.le_add_right,decide_true,Bool.true_and,codePoints,Nat.add_sub_cancel_left]
    change allowed.testBit (readBit z p+numOn z tl)=true at h
    by_cases b : readBit z p=0
    · simpa [b] using ih allowed (by simpa [b] using h)
    · have b1 : readBit z p=1 := (by decide : ∀ z p : Fin 8,readBit z p≠0 → readBit z p=1) _ _ b
      simp only [if_neg b]
      apply ih
      simpa [Nat.testBit_shiftRight,b1] using h

noncomputable def rowOptions (l : Label) (m : Mask) (n : Nat) : Bool :=
  (List.finRange 9).any fun j =>
    let k := ordinaryAt m j
    decide ((∑ u,k u)=4 ∧ spectral 1 k l=16*((cardinal l:ℤ)-2*n))
noncomputable def allowedBits (l : Label) (m : Mask) :=
  unionBits ((List.range 5).map fun n => if rowOptions l m n then (1:Nat) <<< n else 0)
noncomputable def oddMasks (A B G : Mask) (z : Fin 8) := masksAt A B G z

noncomputable def domainAt (A B G : Mask) (l : Label) (z : Fin 8) :=
  domain (cardinal l) z (allowedBits l (oddMasks A B G z))
noncomputable def shared (A B G : Mask) (l : Label) : Nat :=
  let f := domainAt A B G l
  f 2 &&& f 3 &&& f 4 &&& f 5 &&& f 6 &&& f 7
def label7 (i : Fin 7) : Label := ⟨2*(i.val+1),by omega⟩
noncomputable def sixTest (A B G : Mask) : Bool := (List.finRange 7).all fun i => shared A B G (label7 i) != 0

theorem count_score (z : Fin 8) (ps : List (Fin 8)) :
    (ps.map fun p => sign (eval3 p z)).sum=(ps.length:ℤ)-2*(numOn z ps:ℤ) := by
  induction ps with
  | nil => simp [numOn]
  | cons p tl ih =>
    have q := (by decide : ∀ p z : Fin 8,sign (eval3 p z)=1-2*(readBit z p:ℤ)) p z
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one,q]
    change _= _ - 2*((readBit z p+numOn z tl:Nat):ℤ)
    push_cast; ring

theorem six_coverage {A B G : Mask} (key : Key A B G) : sixTest A B G=true := by
  apply List.all_eq_true.mpr
  intro i _
  let l := label7 i
  have props := (by decide : ∀ i : Fin 7,label7 i≠0 ∧ bit (label7 i) 1=0 ∧ cardinal (label7 i)≤4) i
  obtain ⟨pts,req⟩ := key.compatible l props.1 props.2.1
  let ps := List.ofFn pts
  have len : ps.length=cardinal l := List.length_ofFn
  have concrete (z : Fin 8) (hi : 2≤ z.val) :
      (domainAt A B G l z).testBit (codePoints ps)=true := by
    obtain ⟨j,mass,sp⟩ := req z hi
    have sc := count_score z ps
    have packSum : (ps.map fun p => sign (eval3 p z)).sum=∑ j,sign (eval3 (pts j) z) := by
      simp [ps,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    rw [packSum,len] at sc
    have nle : numOn z ps ≤ ps.length := by
      generalize ps = list
      induction list with
      | nil => simp [numOn]
      | cons a lst ih =>
        change readBit z a+numOn z lst≤lst.length+1
        have le := (by decide : ∀ z p : Fin 8,readBit z p≤1) z a; omega
    have b : rowOptions l (masksAt A B G z) (numOn z ps)=true := by
      apply List.any_eq_true.mpr
      exact ⟨j,List.mem_finRange _,decide_eq_true ⟨mass,sp.trans (congrArg (fun v : ℤ => 16*v) sc)⟩⟩
    have cap : numOn z ps≤4 := nle.trans (by rw [len]; exact props.2.2)
    unfold domainAt; rw [←len]
    apply domain_sound
    apply union_mem _ _ _ (List.mem_map_of_mem (List.mem_range.mpr (show numOn z ps<5 by omega)))
    simp [oddMasks,b,Nat.testBit_shiftLeft]
  have d2 := concrete 2 (by decide); have d3 := concrete 3 (by decide)
  have d4 := concrete 4 (by decide); have d5 := concrete 5 (by decide)
  have d6 := concrete 6 (by decide); have d7 := concrete 7 (by decide)
  have yes : (shared A B G l).testBit (codePoints ps)=true := by
    simp [shared,Nat.testBit_and,d2,d3,d4,d5,d6,d7]
  change (shared A B G l != 0)=true
  apply bne_iff_ne.mpr
  intro zero; simp [zero] at yes
end Binary73.Coincident52

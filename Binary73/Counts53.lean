import Binary73.Ord53
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

def Tri (m a b c : Nat) : Prop :=
  a≤b+c ∧ b≤c+a ∧ c≤a+b ∧ a+b+c≤2*m ∧ (a+b+c)%2=0
instance (m a b c : Nat) : Decidable (Tri m a b c) := by unfold Tri; infer_instance

theorem col_triangle (ps : List (Fin 8)) (z w : Fin 8) :
    Tri ps.length (numOn z ps) (numOn w ps) (numOn (z^^^w) ps) := by
  induction ps with
  | nil => decide +revert
  | cons p ps ih =>
    have h1 := (by decide +kernel : ∀ p z w : Fin 8,
      Tri 1 (readBit z p) (readBit w p) (readBit (z^^^w) p)) p z w
    change Tri (ps.length+1) (readBit z p+numOn z ps) (readBit w p+numOn w ps)
      (readBit (z^^^w) p+numOn (z^^^w) ps)
    unfold Tri at *; omega

def sevenTotal (n : Fin 8 → Nat) := n 1+n 2+n 3+n 4+n 5+n 6+n 7
theorem col_total (ps : List (Fin 8)) : sevenTotal (fun z => numOn z ps)%4=0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := (by decide +kernel : ∀ p : Fin 8,sevenTotal (fun z => readBit z p)%4=0) p
    have eq (z : Fin 8) : numOn z (p::ps)=readBit z p+numOn z ps := rfl
    simp only [sevenTotal,eq] at *; omega

structure Counts (k : Fin 8 → Label → Nat) (n : Fin 7 → Fin 8 → Nat) : Prop where
  leSize : ∀ l z,n l z≤osize l
  triangle : ∀ l z w, Tri (osize l) (n l z) (n l w) (n l (z^^^w))
  total : ∀ l,sevenTotal (n l)%4=0
  spec : ∀ l z,z≠0 → spectral (if z=1 then 0 else 1) (k z) (label7 l)=16*((osize l:ℤ)-2*n l z)

theorem local_counts {A B G : Mask} {k tau} (pr : LocalProfile A B G k tau) :
    ∃ n,Counts k n := by
  classical
  choose pts rel using pr.columns
  let ps (l : Fin 7) := List.ofFn (pts l)
  have len (l : Fin 7) : (ps l).length=osize l := List.length_ofFn.trans (size_eq l)
  refine ⟨fun l z => numOn z (ps l),⟨?_,?_,fun l => col_total _,?_⟩⟩
  · intro l z
    rw [←len l]
    generalize ps l = ls
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      have : readBit z a≤1 := (by decide : ∀ z a : Fin 8,readBit z a≤1) z a
      change readBit z a+numOn z ls≤ls.length+1; omega
  · intro l z w; rw [←len]; exact col_triangle _ _ _
  · intro l z nz
    have sc := count_score z (ps l)
    have packSum : ((ps l).map fun p => sign (eval3 p z)).sum=∑ j,sign (eval3 (pts l j) z) := by
      simp [ps,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    rw [packSum,len] at sc
    exact (rel l z nz).trans (congrArg (fun v : ℤ => 16*v) sc)

theorem ordinary_count_id {A B G : Mask} {k tau n} (pr : LocalProfile A B G k tau)
    (v : validMask A ∧ validMask B ∧ validMask G) (cs : Counts k n) (z : Fin 8) (hz : 2≤z.val) :
    ∃ o : Oid,omask o=masksAt A B G z ∧ k z=oval o ∧ ∀ l,n l z=onum o l := by
  obtain ⟨o,m,eq⟩ := ordinary_id pr v z hz
  refine ⟨o,m,eq,fun l => ?_⟩
  have h := cs.spec l z (by intro eq; subst z; contradiction)
  have hn : z≠1 := by intro eq; subst z; contradiction
  rw [if_neg hn,eq,counts_sound] at h
  omega

#print axioms local_counts
#print axioms ordinary_count_id
end Binary73.Coincident52
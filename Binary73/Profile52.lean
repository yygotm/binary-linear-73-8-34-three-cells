import Binary73.Buckets52
import Binary73.Exclusion52

namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

theorem budget19 (p : Parent C U) : nZero C≤19 := by
  have z : (0:C)∈rad C := by simp [rad]; ext; simp [pol,dot]
  have card : ((rad C).erase 0).card=3 := by rw [Finset.card_erase_of_mem z,card_rad p]
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<((rad C).erase 0).card by omega)
  obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hr
  have d := p.distance r.val r.property (fun eq => nz (Subtype.ext eq))
  change 34≤wt r.val at d
  have mod4 := (qzero p r).mp (qrad p r mem)
  have bound := root_budget p r mem nz
  omega

theorem weight_cap (heavy : Heavy71) (p : Parent C U) (hf : full C) (c : C) : wt c.val≤58 := by
  by_cases zero : c=0
  · simp [zero,wt]
  have up := weight_bound heavy p hf c zero
  have n := budget19 p
  have even := p.even c
  by_cases r : c∈rad C
  · rw [if_pos r] at up
    have := root_budget p c r zero; omega
  · rw [if_neg r] at up
    by_cases q : qbit c.val=0
    · rw [if_pos q] at up; omega
    · rw [if_neg q] at up; have mod4 := mt (qzero p c).mpr q; omega

def paperTau (s : Fin 8 → Sites) (e : Q) (t : Fin 8) : ℤ := if normal (s t) e then 1 else 0
theorem exceptional_inverse (s : Fin 8 → Sites) (ch : Chart C U) (d : OddData ch e s) (x : Fin 8) :
    4*difference (row ch s e) x = ∑ t, (3-8*paperTau s e t)*sign (phase s t e)*chi t x := by
  have h := inverse (difference (row ch s e)) x
  have one (i : Fin 8) : chi i x*transform (difference (row ch s e)) i =
      2*((3-8*paperTau s e i)*sign (phase s i e)*chi i x) := by
    rw [d.exceptional]
    by_cases nn : normal (s i) e <;> simp [normalFactor,paperTau,nn] <;> ring
  simp_rw [one,←Finset.mul_sum] at h; omega

-- In a block the same tuple witnesses all six ordinary scores and the e-score.
-- The witnesses k are exactly the multiplicities of the chosen physical rows.
structure LocalProfile (A B G : Mask) (k : Fin 8 → Label → Nat) (tau : Fin 8 → ℤ) : Prop where
  sixDirections : sixTest A B G=true
  binaryTau : ∀ t,tau t=0 ∨ tau t=1
  eMass : (∑ j,k 1 j)=24
  eLimit : ∀ j, fullRow 0 (k 1) j≤58
  eDiff : ∀ x,4*difference (k 1) x=∑ t,(3-8*tau t)*sign ((bits A.val : Word 8) t)*chi t x
  slots : ∀ z : Fin 8,2≤z.val → ∃ a : Fin 9,k z=ordinaryAt (masksAt A B G z) a ∧ (∑ j,k z j)=4
  columns : ∀ i : Fin 7,let l := label7 i
    ∃ pts : Fin (cardinal l) → Fin 8,∀ z : Fin 8,z≠0 →
    spectral (if z=1 then 0 else 1) (k z) l=16*∑ j,sign (eval3 (pts j) z)

theorem physical_profile (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) :
    ∃ (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (A B G : Mask),
      dir b 1=e ∧ OddData ch e s ∧ (∀ z,mask s (dir b z)=masksAt A B G z) ∧
      LocalProfile A B G (fun z => row ch s (dir b z)) (paperTau s e) := by
  obtain ⟨ch,s,b,A,B,G,be,d,key,masks⟩ := physical_masks cell h
  let Z := dir b
  have z0 : Z 0=0 := by change (b (bits 0)).val=0; rw [show (bits 0 : Word 3)=0 by decide,map_zero]; rfl
  have nz (i : Fin 8) (n : i≠0) : Z i≠0 := fun eq => n (dir_inj b (eq.trans z0.symm))
  have ne (i : Fin 8) (n : i≠1) : Z i≠e := fun eq => n (dir_inj b (eq.trans be.symm))
  have p := (cell_iff.mp cell).1
  have q0 := (qzero p e.val).mpr ((h.zeros e h.mem).mpr (Or.inr rfl))
  have q1 (i : Fin 8) (n : i≠0) (m : i≠1) : qbit (Z i).val.val=1 :=
    (by decide : ∀ x : F,x≠0 → x=1) _ (fun eq =>
      ((h.zeros (Z i) (b (bits i.val)).property).mp ((qzero p (Z i).val).mp eq)).elim (nz i n) (ne i m))
  have valid (i : Fin 8) (hi : 2 ≤ (i:Nat)) := mask_even s (Z i) ch d (b (bits i.val)).property
    (nz i (by intro eq; subst i; contradiction)) (ne i (by intro eq; subst i; contradiction))
  refine ⟨ch,s,b,A,B,G,be,d,masks,⟨six_coverage key,?_,by rw [be]; exact d.exceptionalMass,?_,?_,?_,?_⟩⟩
  · intro t; unfold paperTau; split_ifs <;> simp
  · intro j; rw [be]
    let v := shift s e
    have eq := weight_split p ch h.comp e h.ne_zero 0 (orthogonal_phase p ch e.val (h.aligned e h.mem)) (j^^^v)
    have al : alpha 0 0 (j^^^v)=alpha 0 0 j :=
      (by decide +kernel : ∀ (a d : F) (j : Label), alpha 0 0 (j^^^gauge a d)=alpha 0 0 j) _ _ _
    rw [q0,al] at eq
    have up := weight_cap heavy p (full_parent p e h.eight) (e.val+(param ch.a (j^^^v)).val)
    change wt (e.val.val+(param ch.a (j^^^v)).val.val)≤58 at up
    change 34+2*alpha 0 0 j+4*mass ch e.val (j^^^v)≤58
    omega
  · intro x; rw [be]
    have eq : mask s e=A := be ▸ masks 1
    have read (i : Fin 8) : (bits A.val : Word 8) i=phase s i e := eq ▸ decode_mask s e i
    simp_rw [read]; exact exceptional_inverse s ch d x
  · intro i hi
    have n : i≠0 := by intro z; subst i; contradiction
    have ne1 : i≠1 := by intro z; subst i; contradiction
    have t := d.ordinaryMass (Z i) (b (bits i.val)).property (nz i n) (ne i ne1)
    obtain ⟨slot,ok⟩ := ordinary_coverage (row ch s (Z i)) (mask s (Z i)) (valid i hi) t
      (fun j => by rw [decode_mask]; exact d.ordinary _ (b (bits i.val)).property (nz i n) (ne i ne1) j)
    exact ⟨slot,masks i ▸ ok,t⟩
  · intro i
    obtain ⟨pts,v⟩ := even_block_coverage p ch h.comp h.aligned s b (label7 i)
    refine ⟨pts,fun z n => ?_⟩
    have hq : qbit (Z z).val.val=(if z=1 then 0 else 1) := by
      by_cases eq : z=1
      · subst z; change qbit (dir b 1).val.val=_; rw [be]; simpa using q0
      · simpa [eq] using q1 z n eq
    rw [←hq]; exact v z (nz z n)
end
end Binary73.Coincident52

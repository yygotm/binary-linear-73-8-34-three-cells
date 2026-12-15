import Binary73.Phases52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped Classical BigOperators
noncomputable section
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

abbrev Mask := Fin 256
def mask (s : Fin 8 → Sites) (z : Q) : Mask := cube.symm (fun i => phase s i z)
theorem decode_mask (s : Fin 8 → Sites) (z : Q) (i : Fin 8) :
    (bits (mask s z).val : Word 8) i=phase s i z := congrFun (cube.apply_symm_apply _) i
theorem mask_add (s : Fin 8 → Sites) (z w : Q) : mask s (z+w) = mask s z ^^^ mask s w := by
  apply cube.injective
  rw [cube_xor]
  funext i
  exact (decode_mask s (z+w) i).trans (by rw [map_add,←decode_mask s z,←decode_mask s w]; rfl)

def validMask (m : Mask) : Prop := m.val%4=0 ∧ countBits 8 m.val%2=0
instance (m : Mask) : Decidable (validMask m) := by unfold validMask; infer_instance
theorem masks_count : (Finset.univ.filter validMask).card=32 := by decide +kernel

def wal (m : Mask) (x : Fin 8) : ℤ := ∑ i,chi i x*sign ((bits m.val : Word 8) i)
theorem inv_ordinary (k : Label → Nat) (m : Mask)
    (h : ∀ i,transform (difference k) i= -2*sign ((bits m.val : Word 8) i)) (x : Fin 8) :
    4*difference k x = -wal m x := by
  have eq := inverse (difference k) x
  simp_rw [h] at eq
  have term (i : Fin 8) : chi i x*(-2*sign ((bits m.val : Word 8) i)) =
    -2*(chi i x*sign ((bits m.val : Word 8) i)) := by ring
  simp_rw [term,←Finset.mul_sum] at eq
  unfold wal; omega

theorem mask_even (s : Fin 8 → Sites) (z : Q) (ch : Chart C U)
    (d : OddData ch e s) (zd : z∈D U Q) (nz : z≠0) (ne : z≠e) :
    validMask (mask s z) := by
  have h := inv_ordinary (row ch s z) (mask s z)
    (fun i => by rw [decode_mask]; exact d.ordinary z zd nz ne i) 0
  have lo (i : Fin 8) (hi : phase (Q:=Q) s i=0) : (bits (mask s z).val : Word 8) i=0 := by rw [decode_mask,hi]; rfl
  exact (by decide +kernel : ∀ m : Mask,(bits m.val : Word 8) 0=0 → (bits m.val : Word 8) 1=0 →
    wal m 0%4=0 → validMask m) _ (lo 0 d.origin.1) (lo 1 d.origin.2) (by omega)

-- Every integral ordinary row is a signed Walsh difference plus at most one
-- common unit. Slots 0..7 carry the unit; slot 8 denotes no unit.
def diffAt (m : Mask) (x : Fin 8) : ℤ := -wal m x / 4
def ordinaryAt (m : Mask) (slot : Fin 9) (j : Label) : Nat :=
  let x : Fin 8 := ⟨j.val/2,by omega⟩
  (if j.val%2=0 then diffAt m x else -diffAt m x).toNat +
    (if slot.val=x.val then 1 else 0)
theorem ordinary_coverage (k : Label → Nat) (m : Mask) (vm : validMask m)
    (total : (∑ j,k j)=4) (h : ∀ i,transform (difference k) i= -2*sign ((bits m.val : Word 8) i)) :
    ∃ slot : Fin 9, k=ordinaryAt m slot := by
  have dif (x : Fin 8) : diffAt m x = difference k x := by
    have := inv_ordinary k m h x; unfold diffAt; omega
  let ex (x : Fin 8) := min (k (evenIndex x)) (k (oddIndex x))
  let mag (x : Fin 8) := (diffAt m x).toNat + (-diffAt m x).toNat
  have pair (x : Fin 8) : k (evenIndex x) + k (oddIndex x) = mag x+2*ex x := by
    dsimp [mag,ex]; rw [dif]; unfold difference; omega
  have tw : (∑ j,k j) = ∑ x : Fin 8,(k (evenIndex x)+k (oddIndex x)) := by
    simp [Fin.sum_univ_succ,evenIndex,oddIndex]; omega
  rw [tw] at total
  simp_rw [pair,Finset.sum_add_distrib,←Finset.mul_sum] at total
  have lo := (by decide +kernel : ∀ m : Mask,validMask m →
    2 ≤ ∑ x : Fin 8, ((diffAt m x).toNat+(-diffAt m x).toNat)) m vm
  change 2 ≤ ∑ x,mag x at lo
  have maxEx : (∑ x,ex x)≤1 := by omega
  have units : ∃ slot : Fin 9, ∀ x : Fin 8, ex x = if slot.val=x.val then 1 else 0 := by
    by_cases pos : ∃ x,0<ex x
    · obtain ⟨x,hx⟩ := pos
      have hx1 := Finset.single_le_sum (f:=ex) (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
      refine ⟨x.castSucc,fun y => ?_⟩
      by_cases eq : x=y
      · subst y; simp; omega
      · change ex y = if x.val=y.val then 1 else 0
        rw [if_neg (fun hv => eq (Fin.ext hv))]
        have sub : ({x,y}:Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
        have le := Finset.sum_le_sum_of_subset sub (f:=ex)
        simp [eq] at le; omega
    · push Not at pos; exact ⟨8,fun x => by rw [if_neg (show (8:Fin 9).val≠x.val by have := x.isLt; change 8≠x.val; omega)]; exact Nat.eq_zero_of_le_zero (pos x)⟩
  obtain ⟨slot,hs⟩ := units
  refine ⟨slot,?_⟩
  funext j
  let x : Fin 8 := ⟨j.val/2,by omega⟩
  have E := hs x
  change min _ _ = _ at E
  have DI := dif x
  unfold difference at DI
  change _ = (if j.val%2=0 then diffAt m x else -diffAt m x).toNat+_ 
  by_cases ev : j.val%2=0
  · rw [if_pos ev]; have eq : j=evenIndex x := Fin.ext (by dsimp [evenIndex,x]; omega)
    change k j=(diffAt m x).toNat+(if slot.val=x.val then 1 else 0)
    rw [eq]; omega
  · rw [if_neg ev]; have eq : j=oddIndex x := Fin.ext (by dsimp [oddIndex,x]; omega)
    change k j=(-diffAt m x).toNat+(if slot.val=x.val then 1 else 0)
    rw [eq]; omega

theorem dchart (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) :
    ∃ b : Word 3 ≃ₗ[F] D U Q, (b (Pi.single 0 1)).val=e := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  let V := D U Q
  letI : AddCommGroup ↥V := Submodule.addCommGroup (R:=F) (M:=Q) V
  let f : V := ⟨e,h.mem⟩
  have fn : f≠0 := fun eq => h.ne_zero (congrArg Subtype.val eq)
  have d := (dim_D (cell_iff.mp cell).1 h.comp).2
  have so := cell.sOne
  have dim : Module.finrank F V=3 := by change Module.finrank F (D U Q)=3; omega
  have li := (linearIndependent_unique_iff (v:=fun _ : Fin 1 => f) (R:=F)).mpr fn
  obtain ⟨b2,h2,hb2⟩ := grow li (by omega)
  obtain ⟨b3,h3,hb3⟩ := grow h2 (by omega)
  have sur := (span_range_eq_top_iff_surjective_fintypeLinearCombination (R:=F) (v:=b3)).mp
    (h3.span_eq_top_of_card_eq_finrank' (by simpa using dim.symm))
  refine ⟨LinearEquiv.ofBijective (Fintype.linearCombination F b3) ⟨h3.fintypeLinearCombination_injective,sur⟩,?_⟩
  change ((Fintype.linearCombination F b3 (Pi.single 0 1)).val)=e
  rw [Fintype.linearCombination_apply_single,one_smul]
  exact congrArg Subtype.val ((hb3 0).trans (hb2 0))
end
end Binary73.Coincident52

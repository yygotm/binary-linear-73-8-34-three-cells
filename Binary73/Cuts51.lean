import Binary73.Incidence51
import Binary73.Chart51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def oddLabel (i : Fin 8) : Label := ⟨1+2*i.val, by omega⟩
def lin (m : Label) : Module.Dual F (Word 4) := Fintype.linearCombination F (smallWord m)
theorem lin_dot (m : Label) (w : Word 4) : lin m w = dot (smallWord m) w := by
  change (∑ i, w i • smallWord m i) = ∑ i, smallWord m i * w i
  simp only [smul_eq_mul,mul_comm]

def dualEnum : Label ≃ Module.Dual F (Word 4) := Equiv.ofBijective lin (by
  constructor
  · intro i j eq
    apply Example50.enumSmall.injective
    change smallWord i=smallWord j
    funext k
    simpa only [lin,Fintype.linearCombination_apply_single,one_smul] using
      DFunLike.congr_fun eq (Pi.single k 1)
  · intro l
    let co : Word 4 := fun j => l (Pi.single j 1)
    obtain ⟨m,hm⟩ := Example50.enumSmall.surjective co
    change smallWord m=co at hm
    refine ⟨m,?_⟩
    apply LinearMap.ext
    intro w
    change lin m w = l w
    rw [lin_dot]
    conv_rhs => rw [←BinaryD26.word_eq_sum_single w,map_sum]
    simp only [map_smul,smul_eq_mul,dot,hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _)

def signedPts (pts : Fin 8 → Word 4) (m : Label) : ℤ := ∑ i,sign (lin m (pts i))
def isSix (t : ℤ) := t=6 ∨ t= -6
instance (t : ℤ) : Decidable (isSix t) := inferInstanceAs (Decidable (_ ∨ _))

/-- Sum over the two possible orientations of a hyperplane. A singleton cut
    then has exactly one orientation and one isolated physical occurrence. -/
private theorem orientations : ∀ x : Word 8,
    (∑ b : F, ∑ i : Fin 8, (if (fun j => b+x j) = unitAt i then 1 else 0 : Nat)) =
    if isSix (∑ j, sign (x j)) then 1 else 0 := by decide +kernel

theorem hits_formula (pts : Fin 8 → Word 4) :
    hits (affineEval pts) = ∑ m : Label, if isSix (signedPts pts m) then 1 else 0 := by
  classical
  let A := affineEval pts
  letI : Fintype (Module.Dual F (Word 4)) := Fintype.ofEquiv Label dualEnum
  let I := fun (x : Domain) (i : Fin 8) => if A x=unitAt i then 1 else 0
  have eq : hits A = ∑ i : Fin 8, ∑ x : Domain, I x i := by
    unfold hits
    rw [Finset.sum_subset (Finset.subset_univ (isolated A)) (by
      intro i _ hi
      have no : ∀ x : Domain, A x ≠ unitAt i := fun x eq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,eq⟩⟩)
      simp [no])]
    apply Finset.sum_congr rfl
    intro i _
    simp [I,Finset.sum_boole]
    congr 2
    ext z; simp only [Finset.mem_univ]
  rw [eq,Finset.sum_comm]
  let e := (Equiv.refl F).prodCongr dualEnum
  rw [←e.sum_comp (fun x : Domain => ∑ i : Fin 8, I x i),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  exact orientations (fun i => lin m (pts i))

private theorem bitParity : ∀ x : Word 8,
    ((∑ i,sign (x i)) = 2 ∨ (∑ i,sign (x i)) = -2 ∨ isSix (∑ i,sign (x i))) →
        (∑ i,x i) = 1 := by decide +kernel

theorem hits_odd_only (pts : Fin 8 → Word 4)
    (odd : ∀ i : Fin 8, signedPts pts (oddLabel i)=2 ∨ signedPts pts (oddLabel i)= -2 ∨ isSix (signedPts pts (oddLabel i))) :
    hits (affineEval pts) = ∑ i : Fin 8, if isSix (signedPts pts (oddLabel i)) then 1 else 0 := by
  have parity (i : Fin 8) : lin (oddLabel i) (∑ k,pts k)=1 := by
    rw [map_sum]; exact bitParity _ (odd i)
  have vsum : (∑ k,pts k)=smallWord 1 := by
    apply (by decide +kernel : ∀ x : Word 4, (∀ i : Fin 8, dot (smallWord (oddLabel i)) x=1) → x=smallWord 1) _
    intro i; rw [←lin_dot]; exact parity i
  have no (m : Label) (h : bit m 1≠1) : ¬isSix (signedPts pts m) := by
    intro bad
    have p := bitParity (fun i => lin m (pts i)) (Or.inr (Or.inr bad))
    rw [←map_sum,vsum,lin_dot] at p
    exact h p
  let test (m : Label) := if isSix (signedPts pts m) then 1 else 0
  let even (i : Fin 8) : Label := ⟨2*i.val,by omega⟩
  have zero (i : Fin 8) : test (even i)=0 := if_neg (no _ ((by decide : ∀ i : Fin 8, bit (even i) 1 ≠ 1) i))
  have split (v : Label → Nat) : (∑ i,v i) = (∑ i : Fin 8,v (even i))+(∑ i : Fin 8,v (oddLabel i)) := by
    simp [Fin.sum_univ_succ,even,oddLabel] <;> omega
  rw [hits_formula]
  change (∑ m,test m)=_
  rw [split,Finset.sum_eq_zero (fun i _ => zero i),zero_add]
end
end Binary73.Trunk51

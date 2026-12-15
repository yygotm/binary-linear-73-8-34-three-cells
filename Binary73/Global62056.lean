import Binary73.Pair62056

namespace Binary73.Leaf62056
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51 Coincident52
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

def good (C : BinaryCode 73) (j : Fin 73) : Prop := ∀ r∈rad C,r.val j=0
def sigma (C : BinaryCode 73) (j : Fin 73) : ℤ := if mixed (column C j)<0 then -1 else 1
def tauTerm (c : C) (j : Fin 73) : ℤ :=
  if good C j then sign (c.val j)*sigma C j else 0
def tau (c : C) : ℤ := ∑ j,tauTerm c j

private theorem mixed_column (p : Parent C U) (hf : full C) (j : Fin 73) :
    mixed (column C j)=16*(if good C j then sigma C j else 0) := by
  let l := column C j
  have h := twice_mixed p l (hf j)
  by_cases yes : good C j
  · have ones (r : C) (hr : r∈rad C) : sign (l r)=1 := by
      change sign (r.val j)=1
      rw [yes r hr]; decide
    have total : (∑ r∈rad C,sign (l r))=4 := by
      rw [Finset.sum_congr rfl ones]; simp [card_rad p]
    have sq := square_gauss p l
    rw [total,←h] at sq
    have factor : (mixed l-16)*(mixed l+16)=0 := by nlinarith only [sq]
    rcases mul_eq_zero.mp factor with neg|pos
    · have m : mixed (column C j)=16 := by change mixed l=16; omega
      norm_num [yes,sigma,m]
    · have m : mixed (column C j)= -16 := by change mixed l= -16; omega
      norm_num [yes,sigma,m]
  · have bad : ¬∀ r∈rad C,r.val j=0 := yes
    push Not at bad
    obtain ⟨r,hr,rj⟩ := bad
    have gv := outside_vanish p l r hr rj
    rw [if_neg yes,mul_zero]; change mixed l=0; omega

theorem tau_bound (c : C) : |tau c| ≤ (nZero C:ℤ) := by
  let v (j : Fin 73) : ℤ := if good C j then 1 else 0
  have point (j : Fin 73) : -v j ≤ tauTerm c j ∧ tauTerm c j ≤ v j := by
    unfold v tauTerm sigma sign
    split_ifs <;> norm_num
  have lo := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (point j).1)
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (point j).2)
  have card : (∑ j,v j)=(nZero C:ℤ) := by simp [v,good,nZero,Finset.sum_boole]
  rw [Finset.sum_neg_distrib,card] at lo
  rw [card] at hi
  exact abs_le.mpr ⟨lo,hi⟩

theorem tau_on_rad (c : C) (hr : c∈rad C) : tau c=tau (0:C) := by
  unfold tau; apply Finset.sum_congr rfl; intro j _
  by_cases g : good C j
  · have zero := g c hr; simp [tauTerm,g,zero]
  · simp [tauTerm,g]

theorem mixed_identity (p : Parent C U) (hf : full C) (c : C) :
    2*(∑ x : C,surplus x*indic (x+c))=720-16*tau c := by
  have sl (x : C) : 2*surplus (x+c) = 5-∑ j,sign ((x+c).val j) := by
    have h : (∑ j,sign ((x+c).val j)) = 73-2*(wt (x+c).val:ℤ) := signed_univ _
    unfold surplus; omega
  have cross (x : C) : 2*(indic x*surplus (x+c)) =
      5*indic x-∑ j,(sign (c.val j)*(indic x*sign (x.val j))) := by
    rw [show 2*(indic x*surplus (x+c))=indic x*(2*surplus (x+c)) by ring,sl,mul_sub,Finset.mul_sum]
    simp only [Submodule.coe_add,Pi.add_apply,sign_add]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro j _; ring
  have col (j : Fin 73) : sign (c.val j)*mixed (column C j)=16*tauTerm c j := by
    rw [mixed_column p hf]; unfold tauTerm; split_ifs <;> ring
  rw [shift_swap,Finset.mul_sum]
  simp_rw [cross,Finset.sum_sub_distrib,←Finset.mul_sum,sum_indic p]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  change 5*144 - ∑ j,sign (c.val j)*mixed (column C j) = _
  simp only [col,←Finset.mul_sum,tau] <;> norm_num


theorem pi_identity (heavy : Heavy71) (p : Parent C U) (hf : full C) (c : C) (hc : c≠0) :
    8*pairPi c = (if c∈rad C then 704 else if qbit c.val=0 then 640 else 676)
      -14*(wt c.val:ℤ)+8*tau c := by
  have m := global_pairs heavy p hf c hc
  have correct := punct_product surplus c hc
  change (∑ x : C,usable x*usable (x+c)) = _ at correct
  rw [m,show surplus (0:C)= -34 by norm_num [surplus,wt]] at correct
  have sc : surplus c=(wt c.val:ℤ)-34 := rfl
  rw [sc] at correct
  have gram : (∑ x : C,surplus x*surplus (x+c))=6272-128*(wt c.val:ℤ) := by omega
  have ex (x : C) : raw x*raw (x+c)=surplus x*surplus (x+c)
      -2*(surplus x*indic (x+c))-2*(indic x*surplus (x+c))+4*(indic x*indic (x+c)) := by
    unfold raw; ring
  have h := raw_correction p c hc
  simp_rw [ex,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at h
  rw [gram,←shift_swap surplus indic,indicator_pairs p] at h
  have mx := mixed_identity p hf c
  rw [show raw c=(wt c.val:ℤ)-34-2*indic c from rfl] at h
  by_cases r : c∈rad C
  · have q := qrad p c r
    rw [if_pos r] at h ⊢
    rw [show indic c=1 by simp [indic,q]] at h
    omega
  · rw [if_neg r] at h ⊢
    by_cases q : qbit c.val=0
    · rw [if_pos q]; rw [show indic c=1 by simp [indic,q]] at h; omega
    · rw [if_neg q]; rw [show indic c=0 by simp [indic,q]] at h; omega

theorem global_nine (heavy : Heavy71) (p : Parent C U) (hf : full C) (c : C)
    (w : wt c.val=54 ∨ wt c.val=56) : pairPi c ≤ 9 := by
  have hc : c≠0 := by rintro rfl; simp [wt] at w
  have eq := pi_identity heavy p hf c hc
  have upper := (abs_le.mp (tau_bound c)).2
  have n := budget19 p
  by_cases r : c∈rad C
  · rw [if_pos r] at eq
    have mod4 := (qzero p c).mp (qrad p c r)
    rcases w with h|h <;> omega
  · rw [if_neg r] at eq
    by_cases q : qbit c.val=0
    · rw [if_pos q] at eq; have mod4 := (qzero p c).mp q; rcases w with h|h <;> omega
    · rw [if_neg q] at eq; rcases w with h|h <;> omega

end
end Binary73.Leaf62056

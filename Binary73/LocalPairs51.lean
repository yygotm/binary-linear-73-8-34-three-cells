import Binary73.OutsideRow51
import Binary73.PairMoment51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

/-- The two aligned ordinary rows have identical odd Fourier coefficients. -/
theorem matching_rows (A B : Label → Nat)
    (eq : ∀ i : Fin 8, hat (fun j => (A j:ℤ)) (oddLabel i) = hat (fun j => (B j:ℤ)) (oddLabel i))
    (abs : ∀ i : Fin 8, hat (fun j => (A j:ℤ)) (oddLabel i)=2 ∨ hat (fun j => (A j:ℤ)) (oddLabel i)= -2) :
    4 ≤ ∑ i,(A i:ℤ)*B i := by
  let d := difference A
  have tr (i) : transform d i=transform (difference B) i := by
    rw [←odd_transform,←odd_transform]; exact eq i
  have same (x) : d x=difference B x := by
    have h := inverse d x
    simp_rw [tr,inverse] at h; omega
  have sq (i) : transform d i^2=4 := by
    rw [←odd_transform]; rcases abs i with h|h <;> rw [h] <;> norm_num
  have pl := parseval8 d
  simp_rw [sq] at pl; norm_num at pl
  have point (x : Fin 8) : d x^2 ≤ (A (evenIndex x):ℤ)*B (evenIndex x)+(A (oddIndex x):ℤ)*B (oddIndex x) := by
    have eq1 : d x=(A (evenIndex x):ℤ)-A (oddIndex x) := rfl
    have eq2 : d x=(B (evenIndex x):ℤ)-B (oddIndex x) := same x
    calc
      d x^2 = ((A (evenIndex x):ℤ)-A (oddIndex x))*((B (evenIndex x):ℤ)-B (oddIndex x)) := by
        rw [←eq1,←eq2,pow_two]
      _ ≤ _ := by nlinarith only [
        mul_nonneg (Int.natCast_nonneg (A (evenIndex x))) (Int.natCast_nonneg (B (oddIndex x))),
        mul_nonneg (Int.natCast_nonneg (A (oddIndex x))) (Int.natCast_nonneg (B (evenIndex x)))]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  rw [split16]; omega

theorem score_match : ∀ x y : Word 5, ∀ r : F,
    sign r*(∑ j,sign (y j))= -3 →
    ((∑ j,sign (x j))=1 ∨ (∑ j,sign (x j))= -1) →
    ((∑ j,sign (x j+y j))=1 ∨ (∑ j,sign (x j+y j))= -1) →
    (∑ j,sign (x j))=sign r*(∑ j,sign (x j+y j)) := by decide +kernel

/-- Each of the six ordinary cosets supplies at least 96 in the scale w-34. -/
theorem local_pairs (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (al : Aligned U Q)
    (f z : Q) (a : Label) (s : Fin 8 → Sites) (bs : ∀ i,Finset.univ.map (s i)=block (odd ch.a i))
    (nz : z≠0) (np : z+f≠0) (zd : z∈D U Q) (pd : z+f∈D U Q)
    (out : outer U z.val=4) (outp : outer U (z+f).val=4)
    (qz : qbit z.val.val=1) (qp : qbit (z+f).val.val=1)
    (peak : ∀ i : Fin 8, sign (bit (oddLabel i) a)*score (s i) f= -3) :
    96 ≤ ∑ j : Label, usable (z.val+(param ch.a j).val)*
      usable (z.val+(param ch.a j).val+(f.val+(param ch.a a).val)) := by
  let y := z+f
  obtain ⟨Az,_,As,Aw⟩ := ordinary_D_row p ch hc al z nz zd out s bs
  obtain ⟨Bz,_,Bs,Bw⟩ := ordinary_D_row p ch hc al y np pd outp s bs
  let A := mult ch z.val
  let B := fun j => mult ch y.val (j^^^a)
  have eq (i : Fin 8) : hat (fun j => (A j:ℤ)) (oddLabel i)=hat (fun j => (B j:ℤ)) (oddLabel i) := by
    change hat (mass ch z.val) _ = hat (fun j => mass ch y.val (j^^^a)) _
    rw [hat_shift,Az,Bz]
    have h : score (s i) z=sign (bit (oddLabel i) a)*score (s i) y :=
      score_match (values (s i) z) (values (s i) f) _ (peak i) (As qz i) (Bs qp i)
    rw [h]; ring
  have abs (i : Fin 8) : hat (fun j => (A j:ℤ)) (oddLabel i)=2 ∨ hat (fun j => (A j:ℤ)) (oddLabel i)= -2 := by
    change hat (mass ch z.val) _=2 ∨ hat (mass ch z.val) _= -2
    rw [Az]; rcases As qz i with h|h <;> omega
  have product := matching_rows A B eq abs
  have lower (j : Label) : 4*(alpha 1 0 j*alpha 1 0 (j^^^a))+16*((A j:ℤ)*B j) ≤
      usable (z.val+(param ch.a j).val)*usable (z.val+(param ch.a j).val+(f.val+(param ch.a a).val)) := by
    have swap : z.val+(param ch.a j).val+(f.val+(param ch.a a).val) = y.val+(param ch.a (j^^^a)).val := by
      rw [chart_xor]; change _=(z.val+f.val)+((param ch.a j).val+(param ch.a a).val); abel
    rw [swap]
    have n1 : z.val+(param ch.a j).val ≠ 0 := fun h => nonzero_shift hc z nz _ (congrArg Subtype.val h)
    have n2 : y.val+(param ch.a (j^^^a)).val ≠ 0 := fun h => nonzero_shift hc y np _ (congrArg Subtype.val h)
    have qy : qbit y.val.val=1 := qp
    simp only [usable,if_neg n1,if_neg n2,surplus,Submodule.coe_add,Aw,Bw,qz,qy]
    have hA : mass ch z.val j=(A j:ℤ) := rfl
    have hB : mass ch y.val (j^^^a)=(B j:ℤ) := rfl
    rw [hA,hB]
    have non (x : Label) : 0 ≤ alpha 1 0 x := by unfold alpha; split_ifs <;> decide
    nlinarith only [mul_nonneg (non j) (Int.natCast_nonneg (B j)),mul_nonneg (non (j^^^a)) (Int.natCast_nonneg (A j))]
  have overlap := (by decide +kernel : ∀ a : Label, 8 ≤ ∑ j,alpha 1 0 j*alpha 1 0 (j^^^a)) a
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lower j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  omega
end
end Binary73.Trunk51

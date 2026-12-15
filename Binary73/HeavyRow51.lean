import Binary73.Coverage51
import Binary73.FZero49
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

theorem split16 (v : Label → ℤ) :
    (∑ i,v i) = ∑ i : Fin 8, (v (evenIndex i)+v (oddIndex i)) := by
  simp [Fin.sum_univ_succ,evenIndex,oddIndex]; ring

theorem odd_transform (k : Label → Nat) (i : Fin 8) :
    hat (fun u => (k u:ℤ)) (oddLabel i) = transform (difference k) i := by
  rw [hat,split16]
  unfold transform
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨h1,h2⟩ := (by decide +kernel : ∀ l x : Fin 8,
    sign (bit (oddLabel l) (evenIndex x)) = chi l x ∧ sign (bit (oddLabel l) (oddIndex x)) = -chi l x) i j
  simp only [h1,h2,difference]; ring

theorem parseval8 (d : Fin 8 → ℤ) : 8*∑ x,d x^2 = ∑ i, transform d i^2 := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ x, (∑ i,chi i x*transform d i)*d x := by
      apply Finset.sum_congr rfl; intro x _; rw [inverse]; ring
    _ = ∑ i, ∑ x, (chi i x*d x)*transform d i := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intros; ring
    _ = _ := by simp only [←Finset.sum_mul,←pow_two,transform]

/-- A mass-eight row with all eight odd coefficients of absolute value six
    contains an occurrence of multiplicity at least six. -/
theorem all_minor_heavy (k : Label → Nat) (total : (∑ i,k i)=8)
    (six : ∀ i : Fin 8, isSix (hat (fun u => (k u:ℤ)) (oddLabel i))) :
    ∃ u : Label, 6 ≤ k u := by
  let d := difference k
  have tr (i) : transform d i=6 ∨ transform d i= -6 := by
    rw [←odd_transform]; exact six i
  have div (x) : (3:ℤ) ∣ d x := by
    have h : (3:ℤ) ∣ ∑ i,chi i x * transform d i := Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right
      ((tr i).elim (fun e => e ▸ (by decide : (3:ℤ)∣6)) (fun e => e ▸ (by decide : (3:ℤ)∣-6))) _)
    rw [inverse] at h; omega
  have sq (i) : transform d i^2=36 := by rcases tr i with e|e <;> rw [e] <;> norm_num
  have parse := parseval8 d
  simp_rw [sq] at parse
  norm_num at parse
  by_contra! light
  have point (x : Fin 8) : d x^2 ≤ 3*((k (evenIndex x):ℤ)+k (oddIndex x)) := by
    have he := light (evenIndex x)
    have ho := light (oddIndex x)
    have eq : d x = (k (evenIndex x):ℤ)-k (oddIndex x) := rfl
    have h := div x
    have values : d x=0 ∨ d x=3 ∨ d x= -3 := by omega
    rcases values with v|v|v <;> rw [v] <;> norm_num <;> omega
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  rw [←Finset.mul_sum,←split16 (fun u => (k u:ℤ))] at bound
  have cast : (∑ u,(k u:ℤ))=8 := by exact_mod_cast total
  omega

theorem heavy_row (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (z : Q) (zn : z≠0)
    (out : outer U z.val=4) (orth : Intrinsic.evalOn U z.val=0) (qz : qbit z.val.val=0)
    (s : Fin 8 → Sites) (blocks : ∀ i, Finset.univ.map (s i)=block (odd ch.a i))
    (minor : ∀ i, minority (s i) z) : ∃ u : U, 58 ≤ wt (z.val.val+u.val.val) := by
  have zeroForm := orthogonal_phase p ch z.val orth
  have once (i : Fin 8) := row_equations p ch hc z zn 0 zeroForm (odd ch.a i) (oddLabel i) (odd_reads_label ch i)
    ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  let k (i : Label) := (wt (z.val.val+(param ch.a i).val.val)-34)/4
  have t := (once 0).1
  rw [out,qz,(alpha_zero _ ((odd_reads_label ch 0 1).symm.trans (odd_one ch 0))).1] at t
  have hki : (∑ i,(k i:ℤ))=8 := by change (∑ i,mass ch z.val i)=8; omega
  have six (i : Fin 8) : isSix (hat (fun u => (k u:ℤ)) (oddLabel i)) := by
    have h := (once i).2
    rw [qz,(alpha_zero _ ((odd_reads_label ch i 1).symm.trans (odd_one ch i))).2.2.1,
      block_sum_sites _ _ (blocks i) z] at h
    have m := (five_scores (values (s i) z)).2.2.mp (minor i)
    change hat (mass ch z.val) (oddLabel i)=6 ∨ hat (mass ch z.val) (oddLabel i)= -6; omega
  obtain ⟨u,hu⟩ := all_minor_heavy k (by exact_mod_cast hki) six
  exact ⟨param ch.a u,by dsimp [k] at hu; omega⟩
end
end Binary73.Trunk51

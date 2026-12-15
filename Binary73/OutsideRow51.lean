import Binary73.HeavyRow51
import Binary73.Frame51
import Binary73.Delta51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

def xorShift (a : Label) : Label ≃ Label where
  toFun i := i ^^^ a
  invFun i := i ^^^ a
  left_inv := (by decide : ∀ a i : Label,(i ^^^ a) ^^^ a=i) a
  right_inv := (by decide : ∀ a i : Label,(i ^^^ a) ^^^ a=i) a

theorem sign_shift (m i a : Label) : sign (bit m (i^^^a)) = sign (bit m i)*sign (bit m a) := by
  change sign (dot _ (smallWord (i^^^a))) = _
  rw [(by decide +kernel : ∀ i a : Label,smallWord (i^^^a)=smallWord i+smallWord a) i a,dot_add_right,sign_add]; rfl

theorem hat_shift (k : Label → ℤ) (a m : Label) :
    hat (fun i => k (i^^^a)) m=sign (bit m a)*hat k m := by
  have inv := (xorShift a).sum_comp (fun i => k (i^^^a)*sign (bit m i))
  change (∑ i, k ((i^^^a)^^^a)*sign (bit m (i^^^a)))=hat (fun i => k (i^^^a)) m at inv
  simp_rw [(by decide : ∀ i a : Label,(i^^^a)^^^a=i),sign_shift,←mul_assoc,←Finset.sum_mul] at inv
  rw [←inv]; unfold hat; ring

theorem hat_peak (k : Label → ℤ) (pos : ∀ i,0≤k i) (a m : Label) :
    2*k a-(∑ i,k i) ≤ sign (bit m a)*hat k m := by
  let b := sign (bit m a)
  have bound (i : Label) : (if i=a then 2*k a else 0)-k i ≤ b*(k i*sign (bit m i)) := by
    by_cases eq : i=a
    · subst i; simp only [ite_true]; unfold b; by_cases z : bit m a=0 <;> simp [sign,z] <;> omega
    · rw [if_neg eq]; have := pos i
      by_cases z : bit m a=0 <;> by_cases w : bit m i=0 <;> simp [b,sign,z,w] <;> omega
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  simpa only [b,hat,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.mul_sum] using h

def score (s : Sites) (z : Q) : ℤ := ∑ i,sign (values s z i)
def mult (ch : Chart C U) (z : C) (i : Label) := (wt (z.val+(param ch.a i).val.val)-34)/4

theorem ordinary_D_row (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q)
    (al : Aligned U Q) (z : Q) (zn : z≠0) (zd : z∈D U Q) (out : outer U z.val=4)
    (s : Fin 8 → Sites) (blocks : ∀ i,Finset.univ.map (s i)=block (odd ch.a i)) :
    (∀ i, hat (mass ch z.val) (oddLabel i)= -2*score (s i) z) ∧
    (qbit z.val.val=0 → (∑ i,mult ch z.val i)=8) ∧
    (qbit z.val.val=1 → ∀ i, score (s i) z=1 ∨ score (s i) z= -1) ∧
    ∀ j, (wt (z.val.val+(param ch.a j).val.val):ℤ) = 34+2*alpha (qbit z.val.val) 0 j +4*mass ch z.val j := by
  have hm := orthogonal_phase p ch z.val (al z zd)
  have on (i : Fin 8) := row_equations p ch hc z zn 0 hm (odd ch.a i) (oddLabel i) (odd_reads_label ch i)
      ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  have cz (i : Fin 8) := alpha_zero _ ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  refine ⟨?_,?_,?_,weight_split p ch hc z zn 0 hm⟩
  · intro i; have h := (on i).2; rw [block_sum_sites _ _ (blocks i) z] at h
    change _ + _ = -4*score (s i) z at h
    rcases (by decide : ∀ q : F,q=0 ∨ q=1) (qbit z.val.val) with q|q <;>
      rw [q] at h <;> obtain ⟨_,_,a,b⟩ := cz i <;> omega
  · intro q; have h := (on 0).1; rw [q,out,(cz 0).1] at h
    have : (∑ i, (mult ch z.val i:ℤ))=8 := by change (∑ i,mass ch z.val i)=8; omega
    exact_mod_cast this
  · intro q i
    obtain ⟨_,non,nom⟩ := score_bound p ch hc z zn 0 hm _ (odd_one ch i) (s i) (blocks i)
    obtain ⟨all,n,m⟩ := five_scores (values (s i) z)
    have noN := n.not.mp (non out); have noM := m.not.mp (nom out rfl q)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at all
    unfold score; omega

/-- At e outside D the restriction of each quintet to D has no nonzero normal,
    so its three-dimensional image meets the five-point frame. -/
theorem all_f_minority (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (al : Aligned U Q)
    (sOne : Intrinsic.sIndex U=1) (e f : Q) (eight : outer U e.val=8) (outside : e∉D U Q)
    (fonly : ∀ z∈D U Q, wt z.val.val%4=0 ↔ z=0 ∨ z=f)
    (s : Sites) (l : Module.Dual F U) (od : l (param ch.a 1)=1) (hs : Finset.univ.map s=block l) :
    minority s f := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
  let L := (diff s Q).comp (D U Q).subtype
  have hm (z : D U Q) := orthogonal_phase p ch z.val.val (al z.val z.property)
  have out (z : D U Q) (n : z.val≠0) := ordinary_outer p ch hc e eight z.val n (fun eq => outside (eq ▸ z.property))
  have B (z : D U Q) (n : z.val≠0) := score_bound p ch hc z.val n 0 (hm z) l od s hs
  have inj : Function.Injective L := by
    rw [←LinearMap.ker_eq_bot]
    apply bot_unique; intro z hz
    change z=0
    by_contra n
    have nz : z.val≠0 := fun eq => n (Subtype.ext eq)
    exact (B z nz).2.1 (out z nz) ((diff_zero s z.val).mp hz)
  have d := (dim_D p hc).2
  obtain ⟨z,hz⟩ := meets_standard L (by rw [LinearMap.finrank_range_of_inj inj]; omega)
  have m := (diff_minor s z.val).mp hz
  have nz : z.val≠0 := by intro eq; rw [eq] at m; exact (by decide : ¬(ones (0:Word 5)=1 ∨ ones (0:Word 5)=4)) m
  by_cases q : qbit z.val.val.val=0
  · exact (((fonly z.val z.property).mp ((qzero p z.val.val).mp q)).resolve_left nz) ▸ m
  · exact False.elim ((B z nz).2.2 (out z nz) rfl ((by decide : ∀ t : F,t≠0 → t=1) _ q) m)
end
end Binary73.Trunk51

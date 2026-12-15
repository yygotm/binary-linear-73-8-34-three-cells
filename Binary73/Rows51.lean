import Binary73.Chart51
import Binary73.Partition51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

def outer (U : Submodule F C) (z : C) := ((Intrinsic.support U)ᶜ.filter fun j => z.val j ≠ 0).card
def alpha (q : F) (m i : Label) : ℤ := if q+qLabel i+bit m i=0 then 1 else 0
def totalA (q : F) (m : Label) := ∑ i, alpha q m i
def hat (k : Label → ℤ) (l : Label) : ℤ := ∑ i, k i * sign (bit l i)
def Ahat (q : F) (m l : Label) := hat (alpha q m) l

private theorem alpha_options : ∀ (q : F) (m l : Label), bit l 1 = 1 →
    (totalA q m = 4 ∧ Ahat q m l = 0) ∨
    (totalA q m = 12 ∧ Ahat q m l = 0) ∨
    (totalA q m = 8 ∧ -4 ≤ Ahat q m l ∧ Ahat q m l ≤ 4) := by decide +kernel

theorem alpha_zero : ∀ l : Label, bit l 1=1 →
    totalA 0 0=4 ∧ totalA 1 0=12 ∧ Ahat 0 0 l=0 ∧ Ahat 1 0 l=0 := by decide +kernel

theorem hat_le (k : Label → ℤ) (pos : ∀ i, 0 ≤ k i) (l : Label) :
    -(∑ i,k i) ≤ hat k l ∧ hat k l ≤ ∑ i,k i := by
  have bound (i) : -k i ≤ k i * sign (bit l i) ∧ k i * sign (bit l i) ≤ k i := by
    rcases (by decide : ∀ t : F, sign t=1 ∨ sign t= -1) (bit l i) with h|h <;> rw [h] <;> specialize pos i <;> constructor <;> nlinarith
  constructor
  · rw [←Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ => (bound i).1
  · exact Finset.sum_le_sum fun i _ => (bound i).2

theorem support_size (p : Parent C U) : (Intrinsic.support U)ᶜ.card = 8 := by
  obtain ⟨V,_,last,_,hs⟩ := p.flag
  have h : (Intrinsic.support U).card = 65 := last ▸ hs 3
  rw [Finset.card_compl,h]; decide

theorem zero_block : block (0 : Module.Dual F U) = (Intrinsic.support U)ᶜ := by
  ext j
  simp only [block,Intrinsic.support,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,not_exists,not_not]
  exact ⟨fun h u => DFunLike.congr_fun h u, fun h => LinearMap.ext h⟩

theorem outer_sum (p : Parent C U) (z : C) :
    (∑ j ∈ block (0 : Module.Dual F U), sign (z.val j)) = 8 - 2*(outer U z : ℤ) := by
  rw [zero_block]
  have val (a : F) : sign a = 1 - 2*(if a≠0 then 1 else 0 : ℤ) := (by decide : ∀ t : F, sign t=1-2*(if t≠0 then 1 else 0 : ℤ)) a
  simp only [val,Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul,mul_one,←Finset.mul_sum,Finset.sum_boole,outer,support_size p]
  norm_num

theorem nonzero_shift (hc : IsCompl U Q) (z : Q) (zn : z ≠ 0) (u : U) :
    z.val.val+u.val.val ≠ 0 := by
  intro eq
  have h : z.val = u.val := Subtype.ext ((add_eq_zero_iff_eq _ _).mp eq)
  exact zn (Subtype.ext (Submodule.disjoint_def.mp hc.disjoint _ (h ▸ u.property) z.property))

def mass (ch : Chart C U) (z : C) (i : Label) : ℤ := ((wt (z.val+(param ch.a i).val.val)-34)/4 : Nat)

theorem weight_split (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (z : Q) (zn : z≠0)
    (m : Label) (hm : ∀ i, qbit (z.val.val+(param ch.a i).val.val) = qbit z.val.val + qLabel i + bit m i) (i : Label) :
    (wt (z.val.val+(param ch.a i).val.val):ℤ) = 34+2*alpha (qbit z.val.val) m i + 4*mass ch z.val i := by
  let w := wt (z.val.val+(param ch.a i).val.val)
  have d : 34 ≤ w := p.distance _ (C.add_mem z.val.property (param ch.a i).val.property)
    (nonzero_shift hc z zn _)
  have ev : 2 ∣ w := p.even (z.val+(param ch.a i).val)
  unfold alpha mass
  rw [←hm]
  change (w:ℤ) = 34+2*(if ((w/2:Nat):F)=0 then 1 else 0)+4*((((w-34)/4:Nat)):ℤ)
  split_ifs with h <;> rw [ZMod.natCast_eq_zero_iff] at h <;> omega

theorem walsh_index (p : Parent C U) (ch : Chart C U) (z : C) (l : Module.Dual F U)
    (n : Label) (hn : ∀ i, l (param ch.a i) = bit n i) :
    (∑ i, (73-2*(wt (z.val+(param ch.a i).val.val):ℤ))*sign (bit n i)) =
      16*(∑ j ∈ block l, sign (z.val j)) := by
  simp_rw [←hn]
  exact ((param ch.a).sum_comp (fun u : U => (73-2*(wt (z.val+u.val.val):ℤ))*sign (l u))).trans (physical_walsh p z l)

theorem bit_zero : ∀ i : Label, bit 0 i=0 := by decide +kernel
theorem odd_char : ∀ n : Label, bit n 1=1 → (∑ i,sign (bit n i))=0 := by decide +kernel

/-- The moment equation in integral form for the actual coset and the actual U-block. -/
theorem row_equations (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (z : Q) (zn : z≠0)
    (m : Label) (hm : ∀ i, qbit (z.val.val+(param ch.a i).val.val) = qbit z.val.val + qLabel i + bit m i)
    (l : Module.Dual F U) (n : Label) (hn : ∀ i, l (param ch.a i) = bit n i) (odd : bit n 1 = 1) :
    totalA (qbit z.val.val) m + 2*(∑ i,mass ch z.val i) = 8*(outer U z.val : ℤ)-12 ∧
    Ahat (qbit z.val.val) m n + 2*hat (mass ch z.val) n = -4*(∑ j ∈ block l,sign (z.val.val j)) := by
  have ws := weight_split p ch hc z zn m hm
  have w0 := walsh_index p ch z.val 0 0 (fun i => (bit_zero i).symm)
  rw [outer_sum p] at w0
  simp only [bit_zero, show sign 0=1 by decide,mul_one] at w0
  have w1 := walsh_index p ch z.val l n hn
  let q := qbit z.val.val
  have shape (i : Label) : 73-2*(wt (z.val.val+(param ch.a i).val.val):ℤ) =
      5-4*alpha q m i-8*mass ch z.val i := by rw [ws]; dsimp [q]; ring
  simp_rw [shape] at w0 w1
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,←Finset.mul_sum] at w0
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,odd_char n odd,mul_zero] at w1
  change (∑ i, alpha q m i) + 2*_ = _ ∧ (∑ i, alpha q m i*sign (bit n i)) + 2*(∑ i, mass ch z.val i*sign (bit n i)) = _
  constructor <;> omega

theorem block_sum_sites (s : Sites) (l : Module.Dual F U) (h : Finset.univ.map s = block l) (z : Q) :
    (∑ j ∈ block l, sign (z.val.val j)) = ∑ i, sign (values s z i) := by
  rw [←h,Finset.sum_map]; rfl

theorem five_scores (x : Word 5) : let score := ∑ i, sign (x i)
    score ∈ ([-5,-3,-1,1,3,5] : List ℤ) ∧
    ((∀ j, x j = x 0) ↔ score = 5 ∨ score = -5) ∧
    ((ones x = 1 ∨ ones x = 4) ↔ score = 3 ∨ score = -3) := by
  revert x; decide +kernel

theorem score_bound (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (z : Q) (zn : z≠0)
    (m : Label) (hm : ∀ i, qbit (z.val.val+(param ch.a i).val.val) = qbit z.val.val + qLabel i + bit m i)
    (l : Module.Dual F U) (od : l (param ch.a 1)=1) (s : Sites) (sites : Finset.univ.map s = block l) :
    3 ≤ outer U z.val ∧
    (outer U z.val=4 → ¬normal s z) ∧
    (outer U z.val=4 → m=0 → qbit z.val.val=1 → ¬minority s z) := by
  obtain ⟨n,hn⟩ := form_label ch.a l
  have odd := (hn 1).symm.trans od
  obtain ⟨tot,coeff⟩ := row_equations p ch hc z zn m hm l n hn odd
  rw [block_sum_sites s l sites z] at coeff
  have budget := hat_le (mass ch z.val) (fun _ => Int.natCast_nonneg _) n
  have al := alpha_options (qbit z.val.val) m n odd
  obtain ⟨vals,norm,minor⟩ := five_scores (values s z)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vals
  refine ⟨by rcases al with h|h|h <;> omega,?_,?_⟩
  · intro four h; have v := norm.mp h; rcases al with h|h|h <;> omega
  · rintro four rfl q h; have v := minor.mp h
    rw [q] at tot coeff
    obtain ⟨_,a,_,b⟩ := alpha_zero n odd
    omega
end
end Binary73.Trunk51

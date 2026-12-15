import Binary73.Coincident51
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

def pol (c : C) : C →+ F where
  toFun x := dot x.val c.val
  map_zero' := by simp [dot]
  map_add' x y := dot_add_left _ _ _
def rad (C : BinaryCode 73) := Finset.univ.filter (fun c : C => pol c=0)
def nZero (C : BinaryCode 73) := (Finset.univ.filter
  (fun j : Fin 73 => ∀ c ∈ rad C,c.val j=0)).card
def indic (x : C) : ℤ := if qbit x.val=0 then 1 else 0
def gauss (l : C →+ F) : ℤ := ∑ x : C,sign (qbit x.val+l x)

theorem cardC (p : Parent C U) : Fintype.card C=256 := by
  rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from p.rank8]; decide
theorem sum_indic (p : Parent C U) : (∑ x : C,indic x)=144 := by
  simpa [indic,qzero p,Intrinsic.delta,Finset.sum_boole] using
    (show (Intrinsic.delta C:ℤ)=144 from by exact_mod_cast p.delta144)
theorem unshifted (p : Parent C U) : gauss (0:C →+ F)=32 := by
  have eq (x : C) : sign (qbit x.val)=2*indic x-1 := by unfold sign indic; split_ifs <;> decide
  simp [gauss,eq,Finset.sum_sub_distrib,←Finset.mul_sum,sum_indic p,cardC p]

theorem shift_gauss (p : Parent C U) (l : C →+ F) (r : C) (inR : r∈rad C) :
    gauss l=sign (qbit r.val+l r)*gauss l := by
  have zero := (Finset.mem_filter.mp inR).2
  have re := Equiv.sum_comp (Equiv.addRight r) (fun x : C => sign (qbit x.val + l x))
  change (∑ x : C,sign (qbit (x.val+r.val)+l (x+r)))=gauss l at re
  have one (x : C) : sign (qbit (x.val+r.val)+l (x+r)) =
      sign (qbit r.val+l r)*sign (qbit x.val+l x) := by
    rw [qbit_add p,map_add,←sign_add]
    have b : dot x.val r.val=0 := DFunLike.congr_fun zero x
    rw [b,add_zero]; exact congrArg sign ((by decide : ∀ a b c d : F,a+b+(c+d)=b+d+(a+c)) _ _ _ _)
  exact re.symm.trans ((Finset.sum_congr rfl (fun x _ => one x)).trans (Finset.mul_sum ..).symm)
theorem qrad (p : Parent C U) (r : C) (hr : r∈rad C) : qbit r.val=0 := by
  have eq := shift_gauss p 0 r hr
  rw [unshifted p] at eq
  simpa [sign] using (show qbit r.val=0 from by
    by_contra h; simpa [sign,h] using eq)
theorem square_gauss (p : Parent C U) (l : C →+ F) :
    gauss l ^ 2 = 256 * ∑ r ∈ rad C,sign (l r) := by
  let g (x : C) := sign (qbit x.val+l x)
  have pairs : gauss l^2=∑ x : C,∑ r : C,g x*g (x+r) := by
    change (∑ x,g x)^2=_
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun z => g x*g z)).symm
  have pr (x r : C) : g x*g (x+r)=sign (qbit r.val+l r)*sign (pol r x) := by
    change sign (qbit x.val+l x)*sign (qbit (x.val+r.val)+l (x+r))=_
    rw [qbit_add p,map_add,←sign_add,←sign_add]
    have eq (a b c d f : F) : (a+b)+(a+c+d+(b+f))=(c+f)+d := by
      revert a b c d f; decide
    exact congrArg sign (eq ..)
  rw [pairs,Finset.sum_comm]; simp_rw [pr,←Finset.mul_sum,char_sum,cardC p]
  unfold rad; rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  by_cases eq : pol r=0
  · have hr : r∈rad C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    simp [eq,qrad p r hr,mul_comm]
  · simp [eq]
theorem card_rad (p : Parent C U) : (rad C).card=4 := by
  have eq := square_gauss p 0
  rw [unshifted p] at eq
  simp [sign] at eq; omega

theorem gauss_bound (p : Parent C U) (l : C →+ F) : |gauss l| ≤ 32 := by
  have up := Finset.sum_le_sum (s:=rad C) (fun r _ => (show sign (l r)≤1 by unfold sign; split <;> decide))
  simp [card_rad p] at up
  have sq := square_gauss p l
  rw [abs_le]; constructor <;> nlinarith

def mixed (l : C →+ F) : ℤ := ∑ x : C,indic x*sign (l x)
theorem twice_mixed (p : Parent C U) (l : C →+ F) (ne : l≠0) :
    2*mixed l=gauss l := by
  have one (x : C) : 2*(indic x*sign (l x))=sign (l x)+sign (qbit x.val+l x) := by
    rw [sign_add]; change 2*((if qbit x.val=0 then 1 else 0)*_)=_
    by_cases q : qbit x.val=0 <;> simp [q,sign] <;> split_ifs <;> decide
  unfold mixed; rw [Finset.mul_sum]; simp_rw [one,Finset.sum_add_distrib,char_sum,if_neg ne,zero_add]
  rfl

theorem outside_vanish (p : Parent C U) (l : C →+ F) (r : C) (rR : r∈rad C) (one : l r≠0) :
    gauss l=0 := by
  have eq := shift_gauss p l r rR
  rw [qrad p r rR,zero_add] at eq
  simp [sign,one] at eq; omega
end
end Binary73.Coincident52

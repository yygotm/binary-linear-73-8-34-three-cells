import Binary73.Directions52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

def insideCorr (V : Submodule F C) (c : V) : ℤ := ∑ x : V,usable x.val*usable (x+c).val

theorem partition_sum (p : Parent C U) (V : Submodule F C) (vc : Fintype.card V=128)
    (y : C) (ny : y∉V) (g : C → ℤ) : (∑ x : C,g x)=(∑ x : V,g x.val)+∑ x : V,g (y+x.val) := by
  let incl (b : Bool × V) : C := (if b.1 then y else 0)+b.2.val
  have cross (x z : V) : x.val≠y+z.val := by
    intro eq; apply ny
    have yz : y=x.val-z.val := by rw [eq]; abel
    rw [yz]; exact V.sub_mem x.property z.property
  have inj : Function.Injective incl := by
    rintro ⟨b,x⟩ ⟨d,z⟩ eq
    cases b <;> cases d <;> simp [incl] at eq ⊢
    · exact eq
    · exact False.elim (cross _ _ eq)
    · exact False.elim (cross _ _ eq.symm)
    · exact eq
  have bij := (Fintype.bijective_iff_injective_and_card incl).mpr ⟨inj,by simp [vc,cardC p]⟩
  have h := (Equiv.ofBijective incl bij).sum_comp g
  rw [←h,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [incl,add_comm]

theorem room_bound (heavy : Heavy71) (p : Parent C U) (hf : full C)
    (V : Submodule F C) (vc : Fintype.card V=128) (fv : ∀ j : Fin 73,atU (U:=V) j≠0)
    (y : C) (ny : y∉V) (r c : V) (hr : ∀ x : V,dot x.val.val r.val.val=0)
    (flip : qbit r.val.val + dot y.val r.val.val=1) (cn : c≠0) (dn : c+r≠0) :
    1024+insideCorr V c+insideCorr V (c+r)≤7920-60*((wt c.val.val:ℤ)+wt (c+r).val.val) := by
  let v (x : V) := surplus (y+x.val)
  have nz (x : V) : y+x.val≠0 := fun h => ny
    ((Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val h)) : y=x.val) ▸ x.property)
  have cor (d : V) (nd : d≠0) :
      insideCorr V d+(∑ x : V,v x*v (x+d))=3960-60*(wt d.val.val:ℤ) := by
    have fullC := global_pairs heavy p hf d.val (fun eq => nd (Subtype.ext eq))
    rw [partition_sum p V vc y ny] at fullC
    change insideCorr V d+(∑ x : V,usable (y+x.val)*usable (y+x.val+d.val))=_ at fullC
    have point (x : V) : usable (y+x.val)*usable (y+x.val+d.val)=v x*v (x+d) := by
      have eq : y+x.val+d.val=y+(x+d).val := add_assoc _ _ _
      rw [eq]; simp only [usable,if_neg (nz x),if_neg (nz (x+d)),v]
    simpa only [point] using fullC
  have l := physical_flip_bound p V vc fv y ny r c hr flip
  change 1024≤∑ x : V,v x*(v (x+c)+v (x+c+r)) at l
  simp_rw [add_assoc _ c r,mul_add,Finset.sum_add_distrib] at l
  have a := cor c cn; have b := cor (c+r) dn
  omega
end
end Binary73.Coincident52


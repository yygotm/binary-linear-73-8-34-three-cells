import Binary73.Room53
import Binary73.Profile52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

abbrev Addr := Fin 8 × Label
def plusAddr (x y : Addr) : Addr := (x.1 ^^^ y.1,x.2 ^^^ y.2)
def origin : Addr := (0,0)

theorem dir_zero (b : Word 3 ≃ₗ[F] D U Q) : dir b 0=0 := by
  change (b (bits 0)).val=0; rw [show (bits 0 : Word 3)=0 by decide,map_zero]; rfl

theorem shift_add (s : Fin 8 → Sites) (z w : Q) : shift s (z+w)=shift s z ^^^ shift s w := by
  simp only [shift,map_add]
  exact (by decide +kernel : ∀ a b c d : F,gauge (a+c) (b+d)=gauge a b ^^^ gauge c d) _ _ _ _

def atAddr (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (x : Addr) : sectionH U :=
  let z := dir b x.1
  let u := param ch.a (x.2 ^^^ shift s z)
  ⟨z.val+u.val,(sectionH U).add_mem (b (bits x.1.val)).property (subU U u.property)⟩

theorem at_zero (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) :
    atAddr ch s b origin=0 := by
  apply Subtype.ext
  change (dir b 0).val+(param ch.a (0^^^shift s (dir b 0))).val=0
  rw [dir_zero]; simp only [shift,map_zero,show gauge 0 0=0 by decide,show (0:Label)^^^0=0 by decide]
  have p0 : param ch.a 0=0 := by change ch.a (smallWord 0)=0; rw [show smallWord 0=0 by decide,map_zero]
  simp [p0]

theorem at_add (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (x y : Addr) :
    atAddr ch s b (plusAddr x y)=atAddr ch s b x+atAddr ch s b y := by
  apply Subtype.ext
  change (dir b (x.1^^^y.1)).val+(param ch.a ((x.2^^^y.2)^^^shift s (dir b (x.1^^^y.1)))).val=_
  rw [dir_xor,shift_add]
  rw [(by decide +kernel : ∀ a b c d : Label,(a^^^b)^^^(c^^^d)=(a^^^c)^^^(b^^^d)) x.2 y.2,chart_xor]
  change (_+_)+(_+_) = (_+_)+(_+_)
  abel

theorem at_injective (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (hc : IsCompl U Q) :
    Function.Injective (atAddr ch s b) := by
  rintro ⟨z,i⟩ ⟨w,j⟩ eq
  let uz := param ch.a (i^^^shift s (dir b z))
  let uw := param ch.a (j^^^shift s (dir b w))
  have hz : (dir b z).val+uz.val=(dir b w).val+uw.val := congrArg Subtype.val eq
  have d : (dir b z).val-(dir b w).val=uw.val-uz.val := sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm uw.val (dir b w).val] using hz)
  have inU : (dir b z).val-(dir b w).val∈U := d ▸ U.sub_mem uw.property uz.property
  have zero := Submodule.disjoint_def.mp hc.disjoint _ inU (Q.sub_mem (dir b z).property (dir b w).property)
  have zw := dir_inj b (Subtype.ext (sub_eq_zero.mp zero))
  subst w
  have ij := (param ch.a).injective (Subtype.ext (add_left_cancel hz))
  exact Prod.ext rfl ((xorShift (shift s (dir b z))).injective ij)

def addrEquiv (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q)
    (cell : Intrinsic.Cell C U 34) (hc : IsCompl U Q) : Addr ≃ sectionH U :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨at_injective ch s b hc,by simp [Addr,section_size cell]⟩)

def rowWeight (k : Fin 8 → Label → Nat) (x : Addr) : ℤ :=
  if x.1=0 then wtLabel x.2 else fullRow (if x.1=1 then 0 else 1) (k x.1) x.2

theorem at_weight (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e)
    (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (be : dir b 1=e) (x : Addr) :
    (wt (atAddr ch s b x).val.val:ℤ)=rowWeight (fun z => row ch s (dir b z)) x := by
  obtain ⟨z,i⟩ := x
  let p := (cell_iff.mp cell).1
  by_cases hz : z=0
  · subst z
    change (wt ((dir b 0).val.val+(param ch.a (i^^^shift s (dir b 0))).val.val):ℤ)=_
    rw [dir_zero]
    simp only [shift,map_zero,show gauge 0 0=0 by decide, (by decide : ∀ j : Label,j^^^0=j),ZeroMemClass.coe_zero,zero_add]
    change (wt (param ch.a i).val.val:ℤ)=wtLabel i
    rw [ch.w]
  · have nz : dir b z≠0 := fun eq => hz (dir_inj b (eq.trans (dir_zero b).symm))
    let d := dir b z
    have q : qbit d.val.val=(if z=1 then 0 else 1) := by
      by_cases he : z=1
      · subst z; exact (qzero p e.val).mpr ((h.zeros e h.mem).mpr (Or.inr rfl)) |> fun he => by simpa [d,be] using he
      · rw [if_neg he]; apply (by decide : ∀ a : F,a≠0 → a=1)
        intro qz
        exact ((h.zeros d (b (bits z.val)).property).mp ((qzero p d.val).mp qz)).elim nz
          (fun eq => he (dir_inj b (eq.trans be.symm)))
    have eq := weight_split p ch h.comp d nz 0 (orthogonal_phase p ch d.val (h.aligned d (b (bits z.val)).property)) (i^^^shift s d)
    have al : alpha (qbit d.val.val) 0 (i^^^shift s d)=alpha (qbit d.val.val) 0 i :=
      (by decide +kernel : ∀ (q a b : F) (i : Label),alpha q 0 (i^^^gauge a b)=alpha q 0 i) _ _ _ _
    rw [al,q] at eq
    rw [rowWeight,if_neg (show (z,i).1≠0 from hz)]; exact eq

def rowValue (k : Fin 8 → Label → Nat) (x : Addr) : ℤ := if x=origin then 0 else rowWeight k x-34
def rowCorr (k : Fin 8 → Label → Nat) (d : Addr) : ℤ :=
  ∑ x : Addr,rowValue k x * rowValue k (plusAddr x d)

theorem at_corr (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) (ch : Chart C U)
    (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (be : dir b 1=e) (d : Addr) :
    insideCorr (sectionH U) (atAddr ch s b d)=rowCorr (fun z => row ch s (dir b z)) d := by
  let a := atAddr ch s b
  have val (x : Addr) : usable (a x).val=rowValue (fun z => row ch s (dir b z)) x := by
    have nz : (a x).val=0 ↔ x=origin := ⟨fun eq => at_injective ch s b h.comp ((Subtype.ext eq).trans (at_zero ch s b).symm),
      fun eq => by rw [eq]; exact congrArg Subtype.val (at_zero ch s b)⟩
    simp only [usable,rowValue,if_congr nz rfl rfl,surplus,at_weight cell h ch s b be,a]
  rw [insideCorr,←(addrEquiv ch s b cell h.comp).sum_comp]
  change (∑ x : Addr,usable (a x).val * usable (a x+a d).val)=_
  simp only [show ∀ x, a x+a d=a (plusAddr x d) from fun x => (at_add ch s b x d).symm,val,rowCorr]
end
end Binary73.Coincident52

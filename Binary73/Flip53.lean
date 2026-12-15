import Binary73.Coord53
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

def room (k : Fin 8 → Label → Nat) (x : Addr) : ℤ := 3960-60*rowWeight k x-rowCorr k x
def flips (k0 : Label) (side : Bool) (z : Fin 2) (i : Fin 4) : Bool :=
  let j : Label := ⟨i.val,by omega⟩
  let low := decide (j≠0 ∧ j≠k0)
  if z=0 then low else xor side low
def lowAddr (z : Fin 2) (i : Fin 4) : Addr := (⟨z.val,by omega⟩,⟨i.val,by omega⟩)
def Fits (k : Fin 8 → Label → Nat) (k0 : Label) (side : Bool) : Prop :=
  ∀ z i, flips k0 side z i=true → ∀ x : Addr,x≠origin → plusAddr x (lowAddr z i)≠origin →
    1024≤room k x+room k (plusAddr x (lowAddr z i))

theorem low_zero (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (i : Fin 4) :
    (atAddr ch s b (lowAddr 0 i)).val=(param ch.a ⟨i.val,by omega⟩).val := by
  change (dir b 0).val + (param ch.a (_^^^shift s (dir b 0))).val=_
  rw [dir_zero]; simp only [shift,map_zero,show gauge 0 0=0 by decide,
    (by decide : ∀ j : Label,j^^^0=j),ZeroMemClass.coe_zero,zero_add]; rfl

theorem low_orth (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) (ch : Chart C U)
    (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (be : dir b 1=e) (z : Fin 2) (i : Fin 4) :
    let r := atAddr ch s b (lowAddr z i)
    (∀ x : sectionH U, dot x.val.val r.val.val=0) ∧ qbit r.val.val=0 := by
  let p := (cell_iff.mp cell).1
  let low : Label := ⟨i.val,by omega⟩
  have korth (l : Label) (hl : l.val<4) (x : sectionH U) :
      dot x.val.val (param ch.a l).val.val=0 :=
    DFunLike.congr_fun (show Intrinsic.evalOn (Intrinsic.radical U) x.val=0 from x.property)
      (⟨(param ch.a l).val,(chart_radical p ch l).mpr hl⟩:Intrinsic.radical U)
  have kq (l : Label) (hl : l.val<4) : qbit (param ch.a l).val.val=0 := by
    change ((wt (param ch.a l).val.val/2:Nat):F)=0; rw [ch.w]
    exact (by decide : ∀ j : Label,j.val<4 → ((wtLabel j/2:Nat):F)=0) l hl
  fin_cases z
  · change (∀ x : sectionH U, dot x.val.val (atAddr ch s b (lowAddr 0 i)).val.val=0) ∧ qbit (atAddr ch s b (lowAddr 0 i)).val.val=0
    rw [low_zero]; exact ⟨korth low i.isLt,kq low i.isLt⟩
  · let l := low ^^^ shift s e
    have hl : l.val<4 := (by decide : ∀ (i : Fin 4) (a b : F),((⟨i.val,by omega⟩:Label)^^^gauge a b).val<4) i _ _
    have eq : (atAddr ch s b (lowAddr 1 i)).val=e.val+(param ch.a l).val := by
      change (dir b 1).val+(param ch.a (low^^^shift s (dir b 1))).val=_; rw [be]
    change (∀ x : sectionH U, dot x.val.val (atAddr ch s b (lowAddr 1 i)).val.val=0) ∧ qbit (atAddr ch s b (lowAddr 1 i)).val.val=0
    rw [eq]; constructor
    · intro x; change dot _ (e.val.val+(param ch.a l).val.val)=_
      rw [dot_add_right,korth l hl,e_orthogonal p h,add_zero]
    · rw [show (e.val+(param ch.a l).val).val=e.val.val+(param ch.a l).val.val from rfl,qbit_add p e.val (param ch.a l).val,
        kq l hl,(qzero p e.val).mpr ((h.zeros e h.mem).mpr (Or.inr rfl)),
        show dot e.val.val (param ch.a l).val.val=0 from DFunLike.congr_fun (h.aligned e h.mem) _]; decide

theorem physical_fits (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e)
    (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (be : dir b 1=e) :
    ∃ (k0 : Label) (side : Bool), k0≠0 ∧ k0.val<4 ∧ Fits (fun z => row ch s (dir b z)) k0 side := by
  let p := (cell_iff.mp cell).1
  let a := atAddr ch s b
  obtain ⟨y,yd⟩ := outside_exists p h cell.sOne
  obtain ⟨k0,kn,kl,pat⟩ := flip_pattern p ch h y yd
  let eps := dot y.val.val (a (lowAddr 1 0)).val.val
  refine ⟨k0,decide (eps=1),kn,kl,?_⟩
  intro z i yes x xn dn
  let r := lowAddr z i
  have one : dot y.val.val (a r).val.val=1 := by
    let j : Label := ⟨i.val,by omega⟩
    let d := dot y.val.val (a (lowAddr 0 i)).val.val
    have eq : (d=1) ↔ j≠0 ∧ j≠k0 := by dsimp [d,a]; rw [low_zero]; exact (pat j i.isLt).1
    fin_cases z
    · exact eq.mpr (of_decide_eq_true yes)
    · have add : a (lowAddr 1 i)=a (lowAddr 1 0)+a (lowAddr 0 i) := by
        exact (congrArg a ((by decide : ∀ j : Fin 4,lowAddr 1 j=plusAddr (lowAddr 1 0) (lowAddr 0 j)) i)).trans (at_add ch s b _ _)
      change dot y.val.val (a (lowAddr 1 i)).val.val=1; rw [add]
      change dot y.val.val (_+_)=1; rw [dot_add_right]
      change eps+d=1
      change xor (decide (eps=1)) (decide (j≠0 ∧ j≠k0))=true at yes
      simp only [←eq] at yes
      exact (by decide : ∀ v w : F,xor (decide (v=1)) (decide (w=1))=true → v+w=1) eps d yes
  have nn (u : Addr) (un : u≠origin) : a u≠0 :=
    fun eq => un (at_injective ch s b h.comp (eq.trans (at_zero ch s b).symm))
  have orth := low_orth cell h ch s b be z i
  have lim := room_bound heavy p (full_parent p e h.eight) (sectionH U) (section_size cell)
    (section_full p h) y.val yd (a r) (a x) orth.1 (by rw [orth.2,one,zero_add])
    (nn x xn) (by rw [←at_add]; exact nn _ dn)
  change 1024+insideCorr _ (atAddr ch s b x)+insideCorr _ (atAddr ch s b x+atAddr ch s b r)≤_ at lim
  rw [←at_add,at_corr cell h ch s b be,at_corr cell h ch s b be,at_weight cell h ch s b be,
    at_weight cell h ch s b be] at lim
  change 1024≤room _ x+room _ (plusAddr x r)
  unfold room; omega

theorem physical_room_profile (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) :
    ∃ (A B G : Mask) (k : Fin 8 → Label → Nat) (tau : Fin 8 → ℤ) (k0 : Label) (side : Bool),
      LocalProfile A B G k tau ∧ k0≠0 ∧ k0.val<4 ∧ Fits k k0 side := by
  obtain ⟨ch,s,b,A,B,G,be,_,_,pr⟩ := physical_profile heavy cell h
  obtain ⟨k0,side,kn,kl,rs⟩ := physical_fits heavy cell h ch s b be
  exact ⟨A,B,G,_,_,k0,side,pr,kn,kl,rs⟩
end
end Binary73.Coincident52

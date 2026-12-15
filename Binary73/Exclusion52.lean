import Binary73.HeavyBounds52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}

def radSpace (C : BinaryCode 73) : Submodule F C where
  carrier := {r | pol r=0}
  zero_mem' := by ext x; simp [pol,dot]
  add_mem' := by
    intro x y hx hy; ext z
    change dot z.val (x.val+y.val)=0
    rw [dot_add_right,show dot z.val x.val=0 from DFunLike.congr_fun hx z,
      show dot z.val y.val=0 from DFunLike.congr_fun hy z,add_zero]
  smul_mem' := by
    intro a x hx
    rcases (by decide : ∀ a : F,a=0 ∨ a=1) a with rfl|rfl
    · simp only [zero_smul,Set.mem_setOf_eq]; ext z; simp [pol,dot]
    · simpa only [one_smul] using hx

theorem rad_weight_sum (p : Parent C U) :
    (∑ r ∈ rad C,(wt r.val:ℤ))=2*(73-(nZero C:ℤ)) := by
  let V := radSpace C
  have eq (r : C) : r∈rad C ↔ r∈V := by simp [rad,V,radSpace]
  have nc : Fintype.card V=4 := (Fintype.card_ofFinset (rad C) eq).trans (card_rad p)
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup V := Submodule.addCommGroup (R:=F) (M:=C) V
  let S := Finset.univ.filter (fun j : Fin 73 => ∀ r∈rad C,r.val j=0)
  have row (j : Fin 73) : ∑ r : V,sign (r.val.val j)=if j∈S then 4 else 0 := by
    let l : V →+ F := (column C j).comp V.subtype.toAddMonoidHom
    have iff : l=0 ↔ j∈S := by
      constructor
      · intro z; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
        intro r hr; exact DFunLike.congr_fun z (⟨r,(eq r).mp hr⟩:V)
      · intro h; ext r; exact (Finset.mem_filter.mp h).2 r.val ((eq r.val).mpr r.property)
    have h := char_sum l; rw [if_congr iff rfl rfl,nc] at h; exact h
  have gram := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => row j)
  rw [Finset.sum_comm] at gram
  have w (r : V) : (∑ j,sign (r.val.val j))=73-2*(wt r.val.val:ℤ) := signed_univ _
  simp only [w,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nc,
    nsmul_eq_mul] at gram
  have rhs : (∑ j : Fin 73,if j∈S then 4 else (0:ℤ))=4*(nZero C:ℤ) := by simp [Finset.sum_ite,S,nZero,mul_comm]
  rw [rhs] at gram
  rw [Finset.sum_subtype (rad C) eq (fun r : C => (wt r.val:ℤ))]
  change 4*73-2*(∑ r : V,(wt r.val.val:ℤ))=4*(nZero C:ℤ) at gram
  change (∑ r : V,(wt r.val.val:ℤ))=_
  omega

theorem root_budget (p : Parent C U) (c : C) (hr : c∈rad C) (cn : c≠0) :
    2*(nZero C:ℤ) ≤ 74-(wt c.val:ℤ) := by
  let S := (rad C).erase 0
  have z0 : (0:C)∈rad C := by simp [rad]; ext; simp [pol,dot]
  have cm : c∈S := Finset.mem_erase.mpr ⟨cn,hr⟩
  have card : (S.erase c).card=2 := by rw [Finset.card_erase_of_mem cm,show S.card=3 by dsimp [S]; rw [Finset.card_erase_of_mem z0,card_rad p]]
  have rest := Finset.sum_le_sum (s:=S.erase c) (g:=fun r : C => (wt r.val:ℤ)) (f:=fun _ => (36:ℤ)) (fun r hm => by
    have rr := Finset.mem_erase.mp (Finset.mem_erase.mp hm).2
    have d := p.distance r.val r.property (fun h => rr.1 (Subtype.ext h))
    have q := (qzero p r).mp (qrad p r rr.2)
    change 34≤wt r.val at d; omega)
  simp [card] at rest
  have sum1 := Finset.sum_erase_add _ (fun r : C => (wt r.val:ℤ)) z0
  have sum2 := Finset.sum_erase_add _ (fun r : C => (wt r.val:ℤ)) cm
  have zeroW : wt (0:C).val=0 := by simp [wt]
  rw [zeroW,rad_weight_sum p] at sum1
  change ((∑ r ∈ S,(wt r.val:ℤ))+(0:Nat))=_ at sum1
  omega



def Terminal (C : BinaryCode 73) : Prop :=
  ∃ c : C, (wt c.val=56 ∧ nZero C≤17) ∨ (wt c.val=58 ∧ nZero C≤13)

theorem terminal_exclusion (heavy : Heavy71) (p : Parent C U) (hf : full C) : ¬Terminal C := by
  rintro ⟨c,hc⟩
  have cn : c≠0 := by rintro rfl; rcases hc with h|h <;> simp [wt] at h
  have B := weight_bound heavy p hf c cn
  rcases hc with ⟨w,n⟩|⟨w,n⟩
  · have q : qbit c.val=0 := by simp [qbit,w]; decide
    by_cases hr : c∈rad C
    · have := root_budget p c hr cn; simp [hr,w] at B; omega
    · simp [hr,q,w] at B; omega
  · have q : qbit c.val≠0 := by simp [qbit,w]; decide
    have nr : c∉rad C := fun h => q (qrad p c h)
    simp [nr,q,w] at B; omega

-- The statement of the remaining finite/profile implication is exposed separately.
def ProducesTerminal : Prop := ∀ (C : BinaryCode 73) (U Q : Submodule F C) (e : Q),
  Heavy71 → Intrinsic.Cell C U 34 → Coincident U Q e → Terminal C

theorem exclusion_of_profiles (bridge : ProducesTerminal) : Heavy71 → CoincidentExclusion := by
  intro heavy C U Q cell hc al e ew en ed ez
  exact terminal_exclusion heavy (cell_iff.mp cell).1 (full_parent (cell_iff.mp cell).1 e ew)
    (bridge C U Q e heavy cell ⟨hc,al,ew,en,ed,ez⟩)

theorem trunk_of_profiles (bridge : ProducesTerminal) : ParentCoverage :=
  coverage_of_coincident (exclusion_of_profiles bridge)
end
end Binary73.Coincident52

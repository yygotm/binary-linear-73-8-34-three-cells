import Binary73.E4Walsh112
import Binary73.E4Plane112
import Binary73.F3EPairs93
import Binary73.F1Row107
import Binary73.F1Row106
import Binary73.Types
import Binary73.Intrinsic
import Binary73.Parent51
import Binary73.Chart51
import Binary73.Partition51
import Binary73.Position51
import Binary73.Quintets51
import Binary73.Rows51
import Binary73.Cuts51
import Binary73.OutsideRow51
import Binary73.FZero49
import Binary73.HeavyRow51
import Binary73.F3Point93
import Binary73.F3Transport93
import Binary73.F2ShortRow99
import BinaryBasics.Basic
import CodeArithmetic.Weight
import CodeArithmetic.Walsh

/- Use a single chart, family and physical e-row throughout. -/
namespace Binary73.E4T4
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

theorem tag_four (tag : Fin 8 → Binary73.Trunk51.Kind)
    (noneF : Binary73.Trunk51.tally tag .F = 0)
    (fourE : Binary73.Trunk51.tally tag .E = 4) :
    ∃ a b c f : Fin 8, a ≠ b ∧ a ≠ c ∧ a ≠ f ∧ b ≠ c ∧ b ≠ f ∧ c ≠ f ∧
      tag a = .E ∧ tag b = .E ∧ tag c = .E ∧ tag f = .E ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ f → tag i = .T := by
  unfold Binary73.Trunk51.tally at noneF fourE
  let sites := Finset.univ.filter (fun t => tag t = .E)
  change sites.card = 4 at fourE
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < sites.card by omega)
  have atA : tag a = .E := (Finset.mem_filter.mp ha).2
  have three : (sites.erase a).card = 3 := by
    rw [Finset.card_erase_of_mem ha,fourE]
  obtain ⟨b,c,f,bc,bf,cf,eq⟩ := Finset.card_eq_three.mp three
  have rest (i : Fin 8) : (i ≠ a ∧ tag i = .E) ↔ i = b ∨ i = c ∨ i = f := by
    have mem : i ∈ sites.erase a ↔ i = b ∨ i = c ∨ i = f := by
      rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    simpa only [sites,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and] using mem
  obtain ⟨ba,hb⟩ := (rest b).mpr (Or.inl rfl)
  obtain ⟨ca,hc⟩ := (rest c).mpr (Or.inr (Or.inl rfl))
  obtain ⟨fa,hf⟩ := (rest f).mpr (Or.inr (Or.inr rfl))
  refine ⟨a,b,c,f,Ne.symm ba,Ne.symm ca,Ne.symm fa,bc,bf,cf,atA,hb,hc,hf,?_⟩
  intro i ia ib ic ifreq
  cases h : tag i with
  | F =>
    have mem : i ∈ Finset.univ.filter (fun t => tag t = .F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.card_eq_zero.mp noneF] at mem
    exact (Finset.notMem_empty _ mem).elim
  | E =>
    rcases (rest i).mp ⟨ia,h⟩ with e | e | e
    · exact (ib e).elim
    · exact (ic e).elim
    · exact (ifreq e).elim
  | T => rfl

noncomputable section
open scoped Classical
variable {C : BinaryBasics.BinaryCode 73} {U : Submodule CodeArithmetic.F C}
variable {ch : Binary73.Trunk51.Chart C U} {pos : Binary73.Trunk51.Position C U}

theorem actual_odd (p : Binary73.Trunk51.Parent C U)
    (fam : Binary73.Trunk51.Family pos ch)
    (noneF : Binary73.Trunk51.tally fam.tag .F = 0)
    (fourE : Binary73.Trunk51.tally fam.tag .E = 4) :
    ∃ a b c f : Fin 8, fam.tag a = .E ∧ fam.tag b = .E ∧ fam.tag c = .E ∧ fam.tag f = .E ∧
      Binary73.E4T4.Profile
        (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) a b c f := by
  obtain ⟨a,b,c,f,ab,ac,af,bc,bf,cf,ha,hb,hc,hf,ht⟩ :=
    Binary73.E4T4.tag_four fam.tag noneF fourE
  have nz := Binary73.F1T7.e_ne_zero pos
  have coeff (i : Fin 8) :
      Binary73.FZero.transform
          (Binary73.FZero.difference (Binary73.Trunk51.mult ch pos.e.val)) i =
        -2 * (Binary73.F3Point93.eFactor (fam.tag i) *
          CodeArithmetic.sign (Binary73.F3Point93.pointD fam i (Binary73.F3Point93.eDir pos))) := by
    have law : Binary73.Trunk51.hat (fun u => (Binary73.Trunk51.mult ch pos.e.val u : ℤ))
        (Binary73.Trunk51.oddLabel i) = -2 * Binary73.Trunk51.score (fam.sites i) pos.e :=
      (Binary73.F3Transport93.old_laws p fam (Binary73.F3Point93.eDir pos) nz i).2
    rw [← Binary73.Trunk51.odd_transform,law,Binary73.F3Point93.e_score fam i]
  refine ⟨a,b,c,f,ha,hb,hc,hf,?_⟩
  unfold Binary73.E4T4.Profile
  refine ⟨ab,ac,af,bc,bf,cf,?_,?_,?_,?_,?_⟩
  · rw [coeff a,ha]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · rw [coeff b,hb]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · rw [coeff c,hc]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · rw [coeff f,hf]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num
  · intro i ia ib ic ifreq
    rw [coeff i,ht i ia ib ic ifreq]
    simp only [Binary73.F3Point93.eFactor,CodeArithmetic.sign]
    split <;> norm_num

theorem excludes_leaf044 (heavy : Binary73.Heavy71)
    (cell : Binary73.Intrinsic.Cell C U 34) (pos : Binary73.Trunk51.Position C U) :
    ¬ Binary73.Trunk51.AtLeaf pos 0 4 4 := by
  rintro ⟨ch,fam,noneF,fourE,_⟩
  have p := (Binary73.Trunk51.cell_iff.mp cell).1
  obtain ⟨a,b,c,f,_,_,_,_,h⟩ := Binary73.E4T4.actual_odd p fam noneF fourE
  obtain ⟨spec,bounds⟩ := Binary73.F1T7.real_even p fam
  have dc := congrFun spec 0
  rw [Binary73.F3EPairs93.pairHat_zero] at dc
  apply Binary73.E4T4.impossible
    (s := Binary73.F3EPairs93.sums (Binary73.Trunk51.mult ch pos.e.val)) h
    (Binary73.F1E1.difference_cap (Binary73.Trunk51.mult ch pos.e.val)
      (Binary73.F2Short99.cap_e heavy p ch pos))
    (Binary73.F3EPairs93.compatible (Binary73.Trunk51.mult ch pos.e.val)) dc
  intro j
  rw [spec]
  exact Binary73.F1T7.even_range _ bounds j

end

#check Binary73.E4T4.tag_four
#check Binary73.E4T4.actual_odd
#check Binary73.E4T4.excludes_leaf044

#print axioms Binary73.E4T4.tag_four
#print axioms Binary73.E4T4.actual_odd
#print axioms Binary73.E4T4.excludes_leaf044

end Binary73.E4T4

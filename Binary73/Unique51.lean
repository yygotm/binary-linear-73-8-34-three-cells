import Binary73.Coverage51

namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped Classical BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

/-- The complete multiplicity table on the actual 73 sites also rules out
    any additional size-five block at an even or zero functional. -/
theorem physical_block_table (p : Parent C U) (ch : Chart C U) (l : Module.Dual F U)
    (m : Label) (hm : ∀ i,l (param ch.a i)=bit m i) :
    (block l).card = if m=0 then 8 else if bit m 1=1 then 5 else if bit m 2=1 then 4 else 3 := by
  let n (a : Label) : Nat := if a=0 then 8 else if bit a 1=1 then 5 else if bit a 2=1 then 4 else 3
  have table : ∀ a : Label, (∑ i : Label,(73-2*(wtLabel i:ℤ))*sign (bit a i))=16*(n a:ℤ) := by
    dsimp [n]; decide +kernel
  have h := walsh_index p ch 0 l m hm
  simp only [Submodule.coe_zero,zero_add,Pi.zero_apply,show sign 0=1 by decide,
    Finset.sum_const,nsmul_eq_mul,mul_one,ch.w,table] at h
  change (block l).card = n m
  omega

theorem size_five_iff (p : Parent C U) (ch : Chart C U) (l : Module.Dual F U) :
    (block l).card=5 ↔ ∃! i : Fin 8,l=odd ch.a i := by
  rw [←all_odd]
  obtain ⟨m,hm⟩ := form_label ch.a l
  rw [physical_block_table p ch l m hm,hm]
  exact (by decide : ∀ m : Label,
    (if m=0 then 8 else if bit m 1=1 then 5 else if bit m 2=1 then 4 else 3 : Nat)=5 ↔ bit m 1=1) m

/-- The odd functionals depend only on the unique weight-40 word. -/
theorem same_peak (a b : Chart C U) : param a.a 1 = param b.a 1 := by
  obtain ⟨i,hi⟩ := (param a.a).surjective (param b.a 1)
  have w := (a.w i).symm
  rw [hi,b.w] at w
  have eq : i=1 := (by decide : ∀ i : Label,wtLabel i=wtLabel 1 → i=1) i w
  exact eq ▸ hi

theorem reindex_odd (a b : Chart C U) : ∃ g : Fin 8 ≃ Fin 8, ∀ i, odd a.a i=odd b.a (g i) := by
  have matchB (i : Fin 8) : ∃! j, odd a.a i=odd b.a j := (all_odd b _).mp (same_peak a b ▸ odd_one a i)
  let g (i : Fin 8) := (matchB i).exists.choose
  have eq (i) : odd a.a i=odd b.a (g i) := (matchB i).exists.choose_spec
  have inj : Function.Injective g := by
    intro i j h
    have u := (all_odd a _).mp (odd_one a i)
    exact u.unique rfl ((eq i).trans ((congrArg (odd b.a) h).trans (eq j).symm))
  exact ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩, eq⟩

/-- The Fourier sum on a physical block is independent of its enumeration. -/
theorem belongs_reindex (l : Module.Dual F U) (s t : Sites)
    (hs : Finset.univ.map s=block l) (ht : Finset.univ.map t=block l)
    (e f : Q) (k : Kind) : belongs (U:=U) s e f k ↔ belongs (U:=U) t e f k := by
  have eq (z : Q) := (block_sum_sites s l hs z).symm.trans (block_sum_sites t l ht z)
  have norm (z : Q) : normal s z ↔ normal t z := by
    change (∀ j, values s z j=values s z 0) ↔ (∀ j, values t z j=values t z 0)
    rw [(five_scores _).2.1,(five_scores _).2.1,eq z]
  have minor (z : Q) : minority s z ↔ minority t z := by
    unfold minority
    rw [(five_scores _).2.2,(five_scores _).2.2,eq z]
  have full : fullDim s Q ↔ fullDim t Q := forall_congr' (fun z => imp_congr_left (norm z))
  cases k with
  | F => exact and_congr full (minor f)
  | E => exact and_congr full (minor e)
  | T =>
    simp only [belongs,Tclass,norm,minor]

theorem tally_independent {pos : Position C U} {a b : Chart C U}
    (A : Family pos a) (B : Family pos b) (k : Kind) : tally A.tag k=tally B.tag k := by
  obtain ⟨g,hg⟩ := reindex_odd a b
  have same (i) : A.tag i=k ↔ B.tag (g i)=k := by
    rw [←A.exactClass,←B.exactClass]
    exact belongs_reindex (odd a.a i) _ _ (A.blocks i) ((B.blocks (g i)).trans (congrArg block (hg i).symm)) _ _ k
  have h := g.sum_comp (fun j => if B.tag j=k then (1:Nat) else 0)
  unfold tally
  simp only [Finset.card_filter,same]
  exact h

/-- For a fixed aligned position the three counts are independent of the choice
    of chart and of all eight orderings of the five physical coordinates. -/
theorem leaf_unique {pos : Position C U} {a b c i j k : Nat}
    (h : AtLeaf pos a b c) (t : AtLeaf pos i j k) : a=i ∧ b=j ∧ c=k := by
  obtain ⟨_,A,rfl,rfl,rfl⟩ := h
  obtain ⟨_,B,rfl,rfl,rfl⟩ := t
  exact ⟨tally_independent A B .F,tally_independent A B .E,tally_independent A B .T⟩

theorem covers_unique (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (pos : Position C U) :
    ∃! k : Fin 9 × Fin 9, k∈allowed ∧ AtLeaf pos k.1.val (8-k.1.val-k.2.val) k.2.val := by
  obtain ⟨k,hk,leaf⟩ := covers39 heavy cell pos
  refine ⟨k,⟨hk,leaf⟩,?_⟩
  intro j hj
  have eq := leaf_unique hj.2 leaf
  exact Prod.ext (Fin.ext eq.1) (Fin.ext eq.2.2)
end
end Binary73.Trunk51

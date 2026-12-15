import Binary73.Shortening

namespace Binary73
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators Classical

/-- Equal nonzero coordinates cannot occur in the parent. The shortening
map retains all 71 surviving coordinates in one order for both cosets. -/
theorem no_repeated_nonzero (heavy : Heavy71) (C : BinaryCode 73)
    (hr : rank C = 8) (he : EvenCode C) (hd : HasMinDistanceAtLeast C 34)
    {i j : Fin 73} (ne : i ≠ j) (nz : column C i ≠ 0)
    (same : column C i = column C j) : False := by
  classical
  let gone : Finset (Fin 73) := {i,j}
  let kept := goneᶜ
  have hcard : kept.card = 71 := by simp [kept,gone,Finset.card_compl,ne]
  let idx : kept ≃ Fin 71 := Fintype.equivFinOfCardEq (by simpa using hcard)
  let del : C →ₗ[F] Word 71 := {
    toFun := fun x j => x.val (idx.symm j).val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have splitWt (x : C) : wt x.val = wt (del x) + (x.val i).val + (x.val j).val := by
    change hammingNorm x.val = hammingNorm (del x) + _ + _
    simp only [norm_eq_sum]
    have keepSum : (∑ t, ((del x) t).val) = ∑ t ∈ kept, (x.val t).val := by
      calc
        _ = ∑ t : kept, (x.val t.val).val := Equiv.sum_comp idx.symm (fun t => (x.val t.val).val)
        _ = _ := (Finset.sum_subtype kept (fun _ => Iff.rfl) (fun t => (x.val t).val)).symm
    rw [keepSum, ← Finset.sum_compl_add_sum gone]
    have eqg : (∑ t ∈ gone, (x.val t).val) = (x.val i).val + (x.val j).val := by simp [gone,ne]
    rw [eqg]
    exact (Nat.add_assoc _ _ _).symm
  let f := lincol C i
  have fn : f ≠ 0 := by
    intro h; apply nz; ext x; exact DFunLike.congr_fun h x
  let pr := del.comp f.ker.subtype
  have preserve (x : f.ker) : wt (pr x) = wt x.val.val := by
    have hi : x.val.val i = 0 := x.property
    have hj : x.val.val j = 0 := (DFunLike.congr_fun same x.val).symm.trans hi
    simpa [pr,hi,hj] using (splitWt x.val).symm
  have pinj : Function.Injective pr := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply Subtype.ext
    apply hammingNorm_eq_zero.mp
    change wt (x-y).val.val = 0
    have subEq : pr (x-y) = pr x - pr y := pr.map_sub x y
    rw [← preserve, subEq, hxy, sub_self]
    exact hammingNorm_zero
  have dr : rank pr.range = 7 := by
    have dim := Module.Dual.finrank_ker_add_one_of_ne_zero fn
    change Module.finrank F f.ker + 1 = rank C at dim
    exact (LinearMap.finrank_range_of_inj pinj).trans (by omega)
  have de : EvenCode pr.range := by
    rintro ⟨_,x,rfl⟩
    exact (preserve x).symm ▸ he x.val
  have dd : HasMinDistanceAtLeast pr.range 34 := by
    rintro _ ⟨x,rfl⟩ hn
    rw [show hammingNorm (pr x) = _ from preserve x]
    apply hd _ x.val.property
    intro hz
    have h0 : x=0 := Subtype.ext (Subtype.ext hz)
    exact hn (h0 ▸ map_zero _)
  obtain ⟨y,hy⟩ : ∃ y : C, y.val i ≠ 0 := by
    by_contra! h
    apply nz
    ext x
    exact h x
  have h1 : y.val i = 1 := (by decide : ∀ a : F, a ≠ 0 → a=1) _ hy
  apply no_shortened_coset heavy pr.range dr de dd (del y)
  rintro ⟨_,x,rfl⟩
  have hi : x.val.val i = 0 := x.property
  have i1 : (y+x.val).val i=1 := by change y.val i+x.val.val i=1; rw [hi,h1,add_zero]
  have j1 : (y+x.val).val j=1 := (DFunLike.congr_fun same (y+x.val)).symm.trans i1
  have nonzero : (y+x.val).val ≠ 0 := by
    intro h
    have h' := congrFun h i
    rw [i1] at h'
    exact one_ne_zero h'
  have low := hd _ (y+x.val).property nonzero
  change 34 ≤ wt (y+x.val).val at low
  rw [splitWt,i1,j1,show (1:F).val=1 by decide, map_add] at low
  change 32 ≤ wt (del y + del x.val)
  omega
end Binary73

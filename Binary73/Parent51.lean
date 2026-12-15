import Binary73.Bridge50

namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}

/-- The parent before splitting on the rank of its pairing with rad(U). -/
structure Parent (C : BinaryCode 73) (U : Submodule F C) : Prop where
  rank8 : rank C = 8
  even : EvenCode C
  flag : Intrinsic.FlagEnd01 C U
  typeA : Intrinsic.TypeA U
  outside : Intrinsic.NoOuterThree U
  delta144 : Intrinsic.delta C = 144
  distance : HasMinDistanceAtLeast C 34

theorem cell_iff : Intrinsic.Cell C U 34 ↔ Parent C U ∧ Intrinsic.sIndex U = 1 := by
  constructor
  · intro h
    exact ⟨⟨h.rank8,h.even,h.flag,h.typeA,h.outside,h.delta144,h.distance⟩,h.sOne⟩
  · rintro ⟨p,s⟩
    exact ⟨p.rank8,p.even,p.flag,p.typeA,p.outside,p.delta144,s,p.distance⟩

theorem dim_four (p : Parent C U) : Module.finrank F U = 4 := by
  obtain ⟨V,_,last,dims,_⟩ := p.flag
  exact last ▸ dims 3

/-- Twelve weight-34 vectors and their translate cannot be disjoint in a four-space.
    Their intersection provides two weight-34 words with sum of weight 34. -/
theorem pairing_nonzero (p : Parent C U) : ∃ x y : U, dot x.val.val y.val.val ≠ 0 := by
  classical
  let A := Finset.univ.filter (fun x : U => wt x.val.val = 34)
  have nA : A.card = 12 := p.typeA.1
  have cardU : Fintype.card U = 16 := by
    rw [Module.card_eq_pow_finrank (K:=F),dim_four p]
    decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have wx : wt x.val.val = 34 := (Finset.mem_filter.mp hx).2
  by_contra! hz
  let t : U ≃ U := Equiv.addLeft x
  have sub : A.map t.toEmbedding ⊆ Aᶜ := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hu
    apply Finset.mem_compl.mpr
    intro hm
    have wy := (Finset.mem_filter.mp hy).2
    have wxy := (Finset.mem_filter.mp hm).2
    change wt (x.val.val + y.val.val) = 34 at wxy
    have hw := weight_add x.val.val y.val.val
    have hd : 2 ∣ overlap x.val.val y.val.val := (ZMod.natCast_eq_zero_iff _ _).mp
      ((overlap_mod _ _).trans (hz x y))
    change hammingNorm _ = 34 at wx wy wxy
    omega
  have h := Finset.card_le_card sub
  rw [Finset.card_map,Finset.card_compl,nA,cardU] at h
  omega

theorem radical_dim_le_two (p : Parent C U) : Module.finrank F (Intrinsic.radical U) ≤ 2 := by
  obtain ⟨x,y,hxy⟩ := pairing_nonzero p
  let L : C →ₗ[F] F := (LinearMap.applyₗ x).comp (Intrinsic.evalOn U)
  let W := U ⊓ L.ker
  have hx0 : dot x.val.val x.val.val = 0 := by
    change (∑ i, x.val.val i * x.val.val i) = 0
    rw [← overlap_mod,overlap_self,ZMod.natCast_eq_zero_iff]
    exact p.even x.val
  have h1 : Intrinsic.radical U < W := by
    apply lt_of_le_of_ne
    · intro z hz
      rcases (show z ∈ U ∧ Intrinsic.evalOn U z = 0 from hz) with ⟨zu,zk⟩
      refine ⟨zu,?_⟩
      change (Intrinsic.evalOn U z) x = 0
      rw [zk]; rfl
    · intro he
      have hxW : x.val ∈ W := ⟨x.property,hx0⟩
      rw [←he] at hxW
      have zk : Intrinsic.evalOn U x.val = 0 := hxW.2
      have hh : (Intrinsic.evalOn U x.val) y = 0 := by rw [zk]; rfl
      exact hxy hh
  have h2 : W < U := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    have hy : y.val ∈ W := by change y.val ∈ U ⊓ L.ker; rw [he]; exact y.property
    exact hxy ((dot_comm _ _).trans hy.2)
  have := Submodule.finrank_lt_finrank_of_lt h1
  have := Submodule.finrank_lt_finrank_of_lt h2
  have := dim_four p
  omega

theorem s_cases (p : Parent C U) :
    Intrinsic.sIndex U = 0 ∨ Intrinsic.sIndex U = 1 ∨ Intrinsic.sIndex U = 2 := by
  have h := Submodule.finrank_le (LinearMap.range (Intrinsic.evalOn (Intrinsic.radical U)))
  have h' : Module.finrank F (Intrinsic.evalOn (Intrinsic.radical U)).range ≤ Module.finrank F (Intrinsic.radical U) := h.trans_eq (Subspace.dual_finrank_eq (K:=F) (V:=↥(Intrinsic.radical U)))
  have k := radical_dim_le_two p
  unfold Intrinsic.sIndex
  omega
end
end Binary73.Trunk51

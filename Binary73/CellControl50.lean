import Binary73.Control50
namespace Binary73.Example50
open BinaryBasics Binary58 CodeArithmetic EightT
open scoped BigOperators
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem rank8 : rank C = 8 :=
  (LinearMap.finrank_range_of_inj model_inj).trans (by simp [Word,F])
theorem even : EvenCode C := by
  rintro ⟨_,x,rfl⟩; obtain ⟨a,rfl⟩ := cube.surjective x
  change 2 ∣ wt (model (bits a.val))
  rw [weight_model]; exact (by decide : ∀ a : Fin 256, 2 ∣ tab a) a

def enumSmall : Fin 16 ≃ Word 4 := Equiv.ofBijective (fun i => bits i.val)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide +kernel,by simp [Word,F,ZMod.card]⟩)
def enumU := enumSmall.trans (LinearEquiv.ofInjective (gen 4) (gen_inj (by decide))).toEquiv
def enumC := cube.trans fullChart.toEquiv
theorem count_transport {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter (fun a => p (e a))).card := by
  classical
  symm; apply Finset.card_bij' (fun i _ => e i) (fun j _ => e.symm j)
  · intro i h; simpa using h
  · intro j h; simpa using h
  · intro i _; simp
  · intro j _; simp

theorem subC (t : Nat) : Intrinsic.subCount U t =
    (Finset.univ.filter (fun a : Fin 16 => tab (a.castLE (by decide)) = t)).card := by
  classical
  unfold Intrinsic.subCount
  trans (Finset.univ.filter (fun a : Fin 16 => wt (enumU a).val.val = t)).card
  · exact @count_transport (Fin 16) ↥U _ _ enumU (fun u => wt u.val.val = t) _
  apply congrArg Finset.card; apply Finset.ext; intro a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have hp : pad 4 (bits a.val) = bits a.val := (by decide : ∀ a : Fin 16, pad 4 (bits a.val) = bits a.val) a
  change (wt (model (pad 4 (bits a.val))) = t) ↔ _
  rw [hp,show wt (model (bits a.val)) = _ from weight_model (a.castLE (by decide))]
theorem typeA : Intrinsic.TypeA U := by
  unfold Intrinsic.TypeA; rw [subC,subC,subC]; decide +kernel
theorem delta_transport {C₀ : BinaryCode 73} (e : Fin 256 ≃ C₀) : Intrinsic.delta C₀ =
    (Finset.univ.filter (fun a => wt (e a).val % 4 = 0)).card := by
  classical
  exact count_transport e (fun x => wt x.val % 4 = 0)
theorem delta : Intrinsic.delta C = 144 := by
  trans (Finset.univ.filter (fun a : Fin 256 => wt (enumC a).val % 4 = 0)).card
  · exact delta_transport enumC
  change (Finset.univ.filter (fun a : Fin 256 => wt (model (bits a.val)) %4 = 0)).card = _
  simp_rw [weight_model]
  decide +kernel

def ord : Equiv.Perm (Fin 8) where
  toFun := ![3,2,0,1,4,5,6,7]
  invFun := ![2,3,1,0,4,5,6,7]
  left_inv := by decide
  right_inv := by decide
def reorder (p : Equiv.Perm (Fin 8)) : Word 8 →ₗ[F] Word 8 where
  toFun x j := x (p j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def flagged (n : Nat) := lift8.comp ((reorder ord).comp (pad n))
def V (i : Fin 4) := (flagged (i.val+1)).range

theorem mem_ordered {n : Nat} (hn : n≤8) (p : Equiv.Perm (Fin 8)) (w : Word 8) :
    lift8 w ∈ (lift8.comp ((reorder p).comp (pad n))).range ↔ ∀ j : Fin 8, n ≤ (p j).val → w j = 0 := by
  constructor
  · rintro ⟨x,h⟩ j hj
    have hw := congrFun (lift_inj h) j
    simpa [reorder,pad,not_lt.mpr hj] using hw.symm
  · intro h; refine ⟨fun i => w (p.symm (i.castLE hn)),?_⟩
    apply congrArg lift8; funext j
    change (if h : (p j).val < n then w (p.symm _) else 0) = w j
    split
    · simp
    · exact (h j (by omega)).symm

theorem supp_range {n : Nat} (g : Word n →ₗ[F] C) (j : Fin 73) :
    j ∈ Intrinsic.support g.range ↔ ∃ x : Word n, (g x).val j ≠ 0 := by
  classical
  simp only [Intrinsic.support,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨y,x,rfl⟩,h⟩; exact ⟨x,h⟩
  · rintro ⟨x,h⟩; exact ⟨⟨g x,x,rfl⟩,h⟩

def suppBits (i : Fin 4) : Nat := (![4787492786671334965744,7157323185818987397104,7452480101513311289340,7452484605662694735871] : Fin 4 → Nat) i
theorem suppEq (i : Fin 4) : Intrinsic.support (V i) = Finset.univ.filter (fun j : Fin 73 => (suppBits i).testBit j.val) := by
  ext j
  rw [show j ∈ Intrinsic.support (V i) ↔ _ from supp_range (flagged (i.val+1)) j]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (by decide +kernel : ∀ (i : Fin 4) (j : Fin 73),
    (∃ x : Word (i.val+1), ((flagged (i.val+1)) x).val j ≠ 0) ↔ (suppBits i).testBit j.val = true) i j

theorem endV : V 3 = U := by
  ext u; obtain ⟨w,hw⟩ := fullChart.surjective u
  change lift8 w = u at hw; subst u
  change (lift8 w ∈ (flagged 4).range) ↔ (lift8 w ∈ (gen 4).range)
  rw [show (lift8 w ∈ (flagged 4).range) ↔ _ from mem_ordered (by decide : 4≤8) ord w]
  change _ ↔ (lift8 w ∈ (lift8.comp ((reorder (Equiv.refl _)).comp (pad 4))).range)
  rw [mem_ordered (by decide)]
  have h : ∀ j : Fin 8, 4 ≤ (ord j).val ↔ 4 ≤ j.val := by decide
  simp only [h,Equiv.refl_apply]
theorem flag : Intrinsic.FlagEnd01 C U := by
  refine ⟨V,?_,endV,?_,?_⟩
  · intro i j ij u hu
    obtain ⟨w,hw⟩ := fullChart.surjective u
    change lift8 w = u at hw; subst u
    have h := (mem_ordered (by omega : i.val+1≤8) ord w).mp hu
    exact (mem_ordered (by omega : j.val+1≤8) ord w).mpr (fun k hk => h k (by omega))
  · intro i
    have inj : Function.Injective (flagged (i.val+1)) :=
      lift_inj.comp ((show Function.Injective (reorder ord) from fun x y h =>
        funext fun j => by simpa [reorder] using congrFun h (ord.symm j)).comp (pad_inj (by omega)))
    exact (LinearMap.finrank_range_of_inj inj).trans (by simp [Word,F])
  · intro i; rw [suppEq]
    exact (by decide +kernel : ∀ r : Fin 4, (Finset.univ.filter (fun j : Fin 73 => (suppBits r).testBit j.val)).card =
       (![34,51,60,65] : Fin 4 → Nat) r) i
theorem outside : Intrinsic.NoOuterThree U := by
  intro u; obtain ⟨a,rfl⟩ := enumC.surjective u
  rw [←endV,suppEq]
  change (((Finset.univ.filter (fun j : Fin 73 => (suppBits 3).testBit j.val))ᶜ).filter
    (fun j => model (bits a.val) j ≠ 0)).card ≠ 3
  exact (by decide +kernel : ∀ a : Fin 256, (((Finset.univ.filter (fun j : Fin 73 => (suppBits 3).testBit j.val))ᶜ).filter
    (fun j => model (bits a.val) j ≠ 0)).card ≠ 3) a

theorem dot_rad {C₀ : BinaryCode 73} {V₀ : Submodule F C₀} (k : Intrinsic.radical V₀) (u : V₀) :
    dot k.val.val u.val.val = 0 := by
  have eq : Intrinsic.evalOn V₀ k.val = 0 := k.property.2
  exact DFunLike.congr_fun eq u

theorem kernel_rows {C₀ : BinaryCode 73} {V₀ : Submodule F C₀}
    (g : Word 7 →ₗ[F] C₀) (h : ∀ i : Fin 7, Intrinsic.evalOn (Intrinsic.radical V₀) (g (bits (2^i.val))) = 0) :
    g.range ≤ (Intrinsic.evalOn (Intrinsic.radical V₀)).ker := by
  rintro _ ⟨x,rfl⟩
  rw [←BinaryD26.word_eq_sum_single x,map_sum]
  apply Submodule.sum_mem; intro i _
  rw [map_smul]; apply Submodule.smul_mem
  have bit : (Pi.single i 1 : Word 7) = bits (2^i.val) := (by decide : ∀ j : Fin 7, (Pi.single j 1 : Word 7) = bits (2^j.val)) i
  rw [bit]; exact h i

theorem rank_test {C₀ : BinaryCode 73} {V₀ : Submodule F C₀} (g : Word 7 →ₗ[F] C₀)
    (gi : Function.Injective g) (dc : Module.finrank F C₀ = 8)
    (sub : g.range ≤ (Intrinsic.evalOn (Intrinsic.radical V₀)).ker)
    (y : C₀) (k : Intrinsic.radical V₀) (hp : dot y.val k.val.val ≠ 0) : Intrinsic.sIndex V₀ = 1 := by
  let t := Intrinsic.evalOn (Intrinsic.radical V₀)
  have dk := Submodule.finrank_mono sub
  have d7 : Module.finrank F g.range = 7 := (LinearMap.finrank_range_of_inj gi).trans (by simp [Word,F])
  have dt := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=C₀) (V₂:=Module.Dual F (Intrinsic.radical V₀)) t
  have n : t.range ≠ ⊥ := by
    intro ht
    have he : t y = 0 := DFunLike.congr_fun (LinearMap.range_eq_bot.mp ht) y
    exact hp (DFunLike.congr_fun he k)
  have pos : Module.finrank F t.range ≠ 0 := fun h => n (Submodule.finrank_eq_zero.mp h)
  change Module.finrank F t.range = 1
  change Module.finrank F g.range ≤ Module.finrank F t.ker at dk
  omega

theorem kills_H : G.range ≤ (Intrinsic.evalOn (Intrinsic.radical U)).ker := by
  let t := Intrinsic.evalOn (Intrinsic.radical U)
  have low (i : Fin 4) : t (G (bits (2^i.val))) = 0 := by
    ext k
    have mem : G (bits (2^i.val)) ∈ U := by rw [padded_bits]; exact ⟨_, rfl⟩
    change dot (G (bits (2^i.val))).val k.val.val = 0
    calc
      _ = dot k.val.val (G (bits (2^i.val))).val := Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = 0 := dot_rad (V₀:=U) k ⟨_,mem⟩
  have kills (a : Fin 7) : t (G (bits (2^a.val))) = 0 := by
    fin_cases a
    · exact low 0
    · exact low 1
    · exact low 2
    · exact low 3
    · ext k; exact killU _ (gram4 2) k.property.1
    · ext k; exact killU _ (gram4 3) k.property.1
    · ext k; exact killU _ (gram4 4) k.property.1
  exact kernel_rows G kills

theorem radical_rank : Intrinsic.sIndex U = 1 :=
  rank_test (V₀:=U) G (gen_inj (by decide)) rank8 kills_H (lift8 (bits 128)) ⟨G (bits 2),inK 1⟩
    (by decide +kernel : dot (lift8 (bits 128)).val (G (bits 2)).val ≠ 0)

theorem cell : Intrinsic.Cell C U 14 := ⟨rank8,even,flag,typeA,outside,delta,radical_rank,distance⟩
theorem nonvacuous : ∃ (C : BinaryCode 73) (U : Submodule F C),
    Intrinsic.Cell C U 14 ∧ Nonempty (EightTFrame C U) ∧
    (∃ x : C, wt x.val = 14) ∧ ¬ HasMinDistanceAtLeast C 34 :=
  ⟨C,U,cell,frame,attains,fails34⟩
end
end Binary73.Example50
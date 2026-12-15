import Binary73.Position51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

def polar (i j : Label) : F := qLabel (i ^^^ j) - qLabel i - qLabel j
theorem chart_pair (p : Parent C U) (ch : Chart C U) (i j : Label) :
    dot (param ch.a i).val.val (param ch.a j).val.val = polar i j := by
  have h := qbit_add p (param ch.a i).val (param ch.a j).val
  have hz : (param ch.a i).val.val+(param ch.a j).val.val = (param ch.a (i ^^^ j)).val.val :=
    congrArg (fun v : U => v.val.val) (chart_xor ch.a i j).symm
  rw [hz] at h
  simp only [qbit,ch.w] at h
  unfold polar qLabel; linear_combination -h

theorem chart_radical (p : Parent C U) (ch : Chart C U) (i : Label) :
    (param ch.a i).val ∈ Intrinsic.radical U ↔ i.val<4 := by
  have test : ∀ i : Label, (∀ j : Label, polar i j=0) ↔ i.val<4 := by decide +kernel
  rw [←test]
  constructor
  · intro h j
    have hz : Intrinsic.evalOn U (param ch.a i).val=0 := h.2
    exact (chart_pair p ch i j).symm.trans (DFunLike.congr_fun hz (param ch.a j))
  · intro h
    refine ⟨(param ch.a i).property,?_⟩
    apply LinearMap.ext
    intro u; obtain ⟨j,rfl⟩ := (param ch.a).surjective u
    exact (chart_pair p ch i j).trans (h j)

def readPair (ch : Chart C U) (k : Label) : C →ₗ[F] F :=
  (LinearMap.applyₗ (param ch.a k)).comp (Intrinsic.evalOn U)

theorem aligned_exists (p : Parent C U) (ch : Chart C U) :
    ∃ Q : Submodule F C, IsCompl U Q ∧ Aligned U Q := by
  let B := readPair ch 4
  let H := readPair ch 8
  let W := B.ker ⊓ H.ker
  let u := (param ch.a 4).val
  let v := (param ch.a 8).val
  have bu : B u=0 := (chart_pair p ch 4 4).trans (by decide)
  have hu : H u=1 := (chart_pair p ch 4 8).trans (by decide)
  have bv : B v=1 := (chart_pair p ch 8 4).trans (by decide)
  have hv : H v=0 := (chart_pair p ch 8 8).trans (by decide)
  have span : U ⊔ W = ⊤ := by
    apply top_unique
    intro z _
    let t := H z • u + B z • v
    have bt : B t=B z := by simp [t,bu,bv]
    have ht : H t=H z := by simp [t,hu,hv]
    exact Submodule.mem_sup.mpr ⟨t,U.add_mem (U.smul_mem _ (param ch.a 4).property)
      (U.smul_mem _ (param ch.a 8).property),z-t,
      ⟨(show B (z-t)=0 by rw [map_sub,bt,sub_self]),(show H (z-t)=0 by rw [map_sub,ht,sub_self])⟩,by abel⟩
  obtain ⟨Q,dis,cover⟩ := IsModularLattice.exists_disjoint_and_sup_eq (show U ⊓ W ≤ W from inf_le_right)
  have sub : Q ≤ W := cover ▸ le_sup_right
  have disjoint : Disjoint U Q := Submodule.disjoint_def.mpr fun z zu zq =>
    Submodule.disjoint_def.mp dis z ⟨zu,sub zq⟩ zq
  have top : U ⊔ Q=⊤ := by
    apply top_unique
    rw [←span]
    apply sup_le le_sup_left
    rw [←cover]; exact sup_le (inf_le_left.trans le_sup_left) le_sup_right
  refine ⟨Q,⟨disjoint,codisjoint_iff.mpr top⟩,?_⟩
  intro z zd
  have eq0 (k : Label) (hk : k.val < 4) : (Intrinsic.evalOn U z.val) (param ch.a k)=0 :=
    DFunLike.congr_fun (show Intrinsic.evalOn (Intrinsic.radical U) z.val = 0 from zd)
      (⟨(param ch.a k).val,(chart_radical p ch k).mpr hk⟩ : Intrinsic.radical U)
  obtain ⟨m,hm⟩ := form_label ch.a (Intrinsic.evalOn U z.val)
  have m0 : m=0 := (by decide : ∀ n : Label, bit n 1=0 → bit n 2=0 → bit n 4=0 → bit n 8=0 → n=0) _
    ((hm 1).symm.trans (eq0 1 (by decide))) ((hm 2).symm.trans (eq0 2 (by decide)))
    ((hm 4).symm.trans (sub z.property).1) ((hm 8).symm.trans (sub z.property).2)
  apply LinearMap.ext
  intro w; obtain ⟨j,rfl⟩ := (param ch.a).surjective w
  exact (hm j).trans (m0 ▸ bit_zero j)

theorem mask_D_iff (p : Parent C U) (ch : Chart C U) (z : Q) (m : Label)
    (hm : ∀ i, (Intrinsic.evalOn U z.val) (param ch.a i)=bit m i) :
    z ∈ D U Q ↔ ∀ i : Label, i.val<4 → bit m i=0 := by
  constructor
  · intro zd i hi
    exact (hm i).symm.trans (DFunLike.congr_fun
      (show Intrinsic.evalOn (Intrinsic.radical U) z.val=0 from zd)
      (⟨(param ch.a i).val,(chart_radical p ch i).mpr hi⟩ : Intrinsic.radical U))
  · intro h
    change Intrinsic.evalOn (Intrinsic.radical U) z.val=0
    apply LinearMap.ext
    intro k
    let u : U := ⟨k.val,k.property.1⟩
    obtain ⟨i,eq⟩ := (param ch.a).surjective u
    have hi := (chart_radical p ch i).mp (eq ▸ k.property)
    have hv := (hm i).trans (h i hi)
    rw [eq] at hv; exact hv

end
end Binary73.Trunk51

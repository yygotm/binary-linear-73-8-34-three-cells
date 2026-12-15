import Binary73.Types
import Binary73.Heavy71C.Reduce








namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58 Binary73
open scoped BigOperators

theorem heavy71_proved : Binary73.Heavy71 := by
  intro D hk hev hproj hd hz
  classical
  have e : Module.finrank F (Word 7) = Module.finrank F D := by
    rw [Module.finrank_fin_fun]; exact hk.symm
  let φ : Word 7 ≃ₗ[F] D := LinearEquiv.ofFinrankEq (Word 7) D e
  let l : Fin 71 → (Word 7 →ₗ[F] F) :=
    fun i => (LinearMap.proj i).comp (D.subtype.comp φ.toLinearMap)
  let p : Fin 71 → Word 7 := fun i j => l i (Pi.single j 1)
  have hp : ∀ i y, (φ y).val i = dot (p i) y := fun i y => lin_eq_dot (l i) y
  have pinj : Function.Injective p := by
    intro i i' h
    apply hproj.2
    apply AddMonoidHom.ext
    intro x
    change x.val i = x.val i'
    obtain ⟨y, rfl⟩ := φ.surjective x
    rw [hp, hp, h]
  have hcnt : ∀ y, cnt1 (Finset.univ.image p) y = wt (φ y).val := by
    intro y
    unfold cnt1
    rw [Finset.filter_image, Finset.card_image_of_injective _ pinj]
    rw [show wt (φ y).val = (Finset.univ.filter (fun i => (φ y).val i ≠ 0)).card from rfl]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_ne_zero_iff, Function.comp_apply]
    rw [hp, dot_comm]
  have k0 : (0 : Word 7) ∉ Finset.univ.image p := by
    intro h0
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0
    apply hproj.1 i
    apply AddMonoidHom.ext
    intro x
    change x.val i = 0
    obtain ⟨y, rfl⟩ := φ.surjective x
    rw [hp, hi, dot_zero_left]
  have k1 : (Finset.univ.image p).card = 71 := by
    rw [Finset.card_image_of_injective _ pinj]; simp
  have k2 : ∀ f, f ≠ 0 → 34 ≤ cnt1 (Finset.univ.image p) f := by
    intro f hf
    rw [hcnt]
    apply hd _ (φ f).property
    intro h0
    apply hf
    have h1 : φ f = 0 := Subtype.ext h0
    exact φ.injective (h1.trans φ.map_zero.symm)
  have k3 : ∀ f, cnt1 (Finset.univ.image p) f % 2 = 0 := by
    intro f
    rw [hcnt]
    have := hev (φ f)
    omega
  have k4 : ∃ f, cnt1 (Finset.univ.image p) f = 34 := by
    obtain ⟨z, hz⟩ := hz
    refine ⟨φ.symm z, ?_⟩
    rw [hcnt, φ.apply_symm_apply]
    exact hz
  obtain ⟨f, hf⟩ := points71 _ k0 k1 k2 k3 k4
  exact ⟨φ f, by rw [← hcnt]; exact hf⟩

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.heavy71_proved

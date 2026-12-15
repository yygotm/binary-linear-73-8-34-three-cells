import Binary73.Flip53
import Binary73.Lookup52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem valid_xor (a b : Mask) (ha : validMask a) (hb : validMask b) : validMask (a^^^b) := by
  rw [←compress_expand a ha,←compress_expand b hb,←expand_xor]; apply expand_valid

theorem same_key_valid {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}
    {ch : Chart C U} {s : Fin 8 → Sites} {b : Word 3 ≃ₗ[F] D U Q} {A B G : Mask}
    (be : dir b 1=e) (d : OddData ch e s) (tbl : ∀ z,mask s (dir b z)=masksAt A B G z) :
    validMask A ∧ validMask B ∧ validMask G := by
  have ordinary (z : Fin 8) (hz : 2≤z.val) : validMask (masksAt A B G z) := by
    rw [←tbl]; apply mask_even s _ ch d (b (bits z.val)).property
    · intro eq; have eqz := dir_inj b (eq.trans (dir_zero b).symm); subst z; contradiction
    · intro eq; have eqz := dir_inj b (eq.trans be.symm); subst z; contradiction
  have vb : validMask B := ordinary 2 (by decide)
  have vab : validMask (A^^^B) := ordinary 3 (by decide)
  have cancel : (A^^^B)^^^B=A := by
    apply cube.injective
    rw [cube_xor,cube_xor]
    funext i
    exact (by decide : ∀ x y : F, (x+y)+y=x) _ _
  exact ⟨cancel ▸ valid_xor _ _ vab vb,vb,ordinary 4 (by decide)⟩

theorem physical_valid_profile {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}
    (heavy : Heavy71) (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) :
    ∃ (A B G : Mask) (k : Fin 8 → Label → Nat) (tau : Fin 8 → ℤ) (k0 : Label) (side : Bool),
      (validMask A ∧ validMask B ∧ validMask G) ∧
      LocalProfile A B G k tau ∧ k0≠0 ∧ k0.val<4 ∧ Fits k k0 side := by
  obtain ⟨ch,s,b,A,B,G,be,d,tbl,pr⟩ := physical_profile heavy cell h
  obtain ⟨k0,side,kn,kl,fit⟩ := physical_fits heavy cell h ch s b be
  exact ⟨A,B,G,_,_,k0,side,same_key_valid be d tbl,pr,kn,kl,fit⟩

#print axioms physical_valid_profile
end
end Binary73.Coincident52
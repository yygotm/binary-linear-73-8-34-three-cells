import Binary73.Geometric49
import Binary73.Flag
namespace Binary73.Example50
open BinaryBasics Binary58 CodeArithmetic EightT
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

def rows : List (Fin 8 × Nat) := [(0,52942582742918347115),(1,2719106429452509983116),(2,4787492786671334965744),(3,7156764708678836420096),(4,8928219628595486392320),(5,9370945989989913067520),(6,9444732965189534613504),(7,3328071600982210304838)]
def model : Encoder := rowEncoder rows
def C := model.range
def tab (a : Fin 256) : Nat := (#[0,40,36,36,34,34,34,34,34,34,34,34,34,34,34,34,36,36,36,36,34,34,34,34,34,34,38,46,34,34,42,42,14,54,42,42,44,44,36,36,40,40,40,40,44,44,44,44,34,34,34,34,36,36,36,36,40,40,36,44,36,36,36,36,34,38,34,34,36,36,40,36,36,36,36,40,36,40,36,36,34,38,34,34,36,36,36,40,36,36,36,40,40,36,36,36,34,38,34,34,36,36,40,36,36,36,36,40,36,40,36,36,34,38,34,34,36,36,36,40,36,36,36,40,40,36,36,36,34,38,36,36,42,38,32,32,30,42,40,40,36,40,38,30,36,36,38,34,32,40,34,38,36,36,30,34,42,42,40,36,32,36,42,42,36,32,34,34,28,40,38,38,38,42,40,32,34,34,36,32,34,42,36,40,34,34,36,40,36,36,42,38,44,32,38,34,36,36,42,34,36,36,34,34,42,38,32,36,38,38,36,36,38,42,36,32,38,34,32,36,32,40,38,38,44,32,38,34,36,36,42,34,36,36,34,34,42,38,32,36,38,38,36,36,38,42,36,32,38,34,32,36,32,40,38,38] : Array Nat)[a.val]!
theorem weight_model (a : Fin 256) : wt (model (bits a.val)) = tab a := by
  change wt (bits (maskSum rows (bits a.val)) : Word 73) = _
  rw [countBits_spec]
  exact (by decide +kernel : ∀ i : Fin 256, countBits 73 (maskSum rows (bits i.val)) = tab i) a
theorem lower (x : Word 8) (hx : x ≠ 0) : 14 ≤ wt (model x) := by
  obtain ⟨a,rfl⟩ := cube.surjective x
  change 14 ≤ wt (model (bits a.val))
  rw [weight_model]
  apply (by decide : ∀ a : Fin 256, a≠0 → 14 ≤ tab a) a
  rintro rfl; apply hx; funext i; simp [cube,bits]
theorem model_inj : Function.Injective model := by
  apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr
  intro x hx
  by_contra ne; have h := lower x ne
  change model x=0 at hx; rw [hx] at h; simpa [wt] using h

def lift8 := model.rangeRestrict
noncomputable def fullChart : Word 8 ≃ₗ[F] C := LinearEquiv.ofInjective model model_inj
theorem lift_inj : Function.Injective lift8 := fun _ _ h => model_inj (congrArg Subtype.val h)

def pad (n : Nat) : Word n →ₗ[F] Word 8 where
  toFun x j := if h : j.val < n then x ⟨j.val,h⟩ else 0
  map_add' _ _ := by ext j; dsimp; split <;> simp
  map_smul' _ _ := by ext j; dsimp; split <;> simp
theorem pad_inj {n : Nat} (hn : n ≤ 8) : Function.Injective (pad n) := by
  intro x y he; funext j; have h := congrFun he (j.castLE hn)
  simpa [pad] using h
def gen (n : Nat) := lift8.comp (pad n)
def U : Submodule F C := (gen 4).range
def G : Word 7 →ₗ[F] C := gen 7
theorem gen_inj {n : Nat} (h : n≤8) : Function.Injective (gen n) :=
  lift_inj.comp (pad_inj h)
theorem padded_bits (i : Fin 4) : G (bits (2^i.val)) = gen 4 (Pi.single i 1) := by
  apply congrArg lift8
  exact (by decide : ∀ i : Fin 4, pad 7 (bits (2^i.val)) = pad 4 (Pi.single i 1)) i
theorem span4 : Submodule.span F (Set.range fun i : Fin 4 => G (bits (2^i.val))) = U := by
  simp_rw [padded_bits]
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
  · rintro u ⟨x,rfl⟩
    rw [←BinaryD26.word_eq_sum_single x,map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def evalDot (x : C) : C →ₗ[F] F where
  toFun y := dot x.val y.val
  map_add' y z := dot_add_right _ _ _
  map_smul' r y := by rcases (by decide : ∀ r:F, r=0 ∨ r=1) r with rfl|rfl <;> simp [dot]
theorem killU (a : Nat) (h : ∀ i : Fin 4, dot (G (bits a)).val (G (bits (2^i.val))).val = 0) :
    U ≤ (evalDot (G (bits a))).ker := by
  rw [←span4]; apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact h i

theorem gram4 : ∀ a : Fin 5, ∀ i : Fin 4, dot (G (bits ((![1,2,16,32,64] : Fin 5 → Nat) a))).val
    (G (bits (2^i.val))).val = 0 := by decide +kernel
theorem inK (i : Fin 2) : G (bits (2^i.val)) ∈ Intrinsic.radical U := by
  constructor
  · exact padded_bits (i.castLE (by decide)) ▸ (show gen 4 (Pi.single (i.castLE (by decide)) 1) ∈ U from ⟨_,rfl⟩)
  · change Intrinsic.evalOn U (G _) = 0
    ext k
    have h : ∀ j : Fin 4, dot (G (bits (2^i.val))).val (G (bits (2^j.val))).val = 0 := by
      fin_cases i
      · exact gram4 0
      · exact gram4 1
    exact killU _ h k.property

theorem oddTypes : AllT G := by
  exact (by decide +kernel : ∀ i : Fin 8, ∃ p : Fin 8,
    (fibre G i).val.map (phase G) = Tplane p)
theorem frame : Nonempty (EightTFrame C U) := by
  refine ⟨⟨G,gen_inj (by decide),span4,inK 0,?_,oddTypes⟩⟩
  intro k; exact killU _ (gram4 3) k.property.1
theorem distance : HasMinDistanceAtLeast C 14 := by
  rintro _ ⟨x,rfl⟩ ne
  exact lower x (fun h => ne (h ▸ model.map_zero))
theorem attains : ∃ x : C, wt x.val = 14 := ⟨lift8 (bits 32),(weight_model 32).trans (by decide)⟩
theorem fails34 : ¬ HasMinDistanceAtLeast C 34 := by
  rintro hd
  obtain ⟨x,h⟩ := attains
  have hx : x.val ≠ 0 := by intro hz; rw [hz] at h; simpa [wt] using h
  have ht : 34 ≤ wt x.val := hd _ x.property hx
  omega
end Binary73.Example50

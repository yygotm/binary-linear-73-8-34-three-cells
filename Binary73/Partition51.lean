import Binary73.Bridge50
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

inductive Kind | F | E | T deriving DecidableEq, Fintype
def belongs (s : Sites) (e f : Q) (k : Kind) : Prop :=
  match k with
  | .F => Fclass s f
  | .E => Eclass s e
  | .T => Tclass s e U

/-- Four differences from the bit at site 0, in the order of the four remaining sites. -/
def rowKey (x : Word 5) : Fin 16 :=
  ⟨(∑ i : Fin 4, (x i.succ + x 0).val * 2^i.val) % 16, Nat.mod_lt _ (by decide)⟩
def smallMinor (k : Fin 16) : Prop := k ∈ ([1,2,4,8,15] : List (Fin 16))
instance (k : Fin 16) : Decidable (smallMinor k) := inferInstanceAs (Decidable (_ ∈ _))
def good (k : Fin 16) := k ≠ 0 ∧ ¬smallMinor k
instance (k : Fin 16) : Decidable (good k) := inferInstanceAs (Decidable (_ ∧ _))

private theorem key_add : ∀ x y : Word 5, rowKey (x+y) = rowKey x ^^^ rowKey y := by decide +kernel
private theorem key_normal : ∀ x : Word 5, rowKey x = 0 ↔ ∀ i, x i = x 0 := by decide +kernel
private theorem key_minor : ∀ x : Word 5, smallMinor (rowKey x) ↔ ones x = 1 ∨ ones x = 4 := by decide +kernel

/-- Check the restrictions of the three independent directions f,e,h on one physical
    quintet. The other five nonzero directions of their span are ordinary. -/
private theorem mask_frame : ∀ x y h : Fin 16,
    x ≠ 0 → y ≠ 0 → good (x ^^^ y) → good h → good (x ^^^ h) →
    good (y ^^^ h) → good ((x ^^^ y) ^^^ h) →
    (smallMinor x ∧ ¬smallMinor y) ∨ (smallMinor y ∧ ¬smallMinor x) := by decide +kernel


structure OrdinaryBounds (s : Sites) (e f : Q) (U : Submodule F C) : Prop where
  normals : ∀ z : Q, normal s z → z=0 ∨ z=e
  minorities : ∀ z ∈ D U Q, minority s z → z=e ∨ z=f

theorem partition_sites (s : Sites) (e f : Q) (he : e ∈ D U Q) (hf : f ∈ D U Q)
    (en : e ≠ 0) (fn : f ≠ 0) (ne : e ≠ f) (dim : 3 ≤ Module.finrank F (D U Q))
    (bounds : OrdinaryBounds s e f U) : ∃! k, belongs (U:=U) s e f k := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  letI : AddCommGroup ↥(D U Q) := Submodule.addCommGroup (R:=F) (M:=Q) (D U Q)
  let ee : D U Q := ⟨e,he⟩
  let ff : D U Q := ⟨f,hf⟩
  obtain ⟨b,bi,bf,be⟩ := threeChart ff ee (fun h => fn (congrArg Subtype.val h))
    (fun h => en (congrArg Subtype.val h)) (fun h => ne (congrArg Subtype.val h)) dim
  let rd (z : Q) := rowKey (values s z)
  have ad (z w : Q) : rd (z+w) = rd z ^^^ rd w := key_add _ _
  have no (z : Q) : rd z = 0 ↔ normal s z := key_normal _
  have mi (z : Q) : smallMinor (rd z) ↔ minority s z := key_minor _
  let A := Fintype.linearCombination F b
  have ev (i : Fin 3) : A (Pi.single i 1) = b i := by simp [A]
  have ordinary (t : Word 3) (h0 : t ≠ 0) (h1 : t ≠ Pi.single 0 1) (h2 : t ≠ Pi.single 1 1) :
      good (rd (A t).val) := by
    have ni := bi.fintypeLinearCombination_injective
    have zn : (A t).val ≠ 0 := fun h => h0 (ni ((Subtype.ext h : A t = 0).trans (map_zero A).symm))
    have ef : (A t).val ≠ f := fun h => h1 (ni ((Subtype.ext h : A t = ff).trans ((ev 0).trans bf).symm))
    have ee' : (A t).val ≠ e := fun h => h2 (ni ((Subtype.ext h : A t = ee).trans ((ev 1).trans be).symm))
    exact ⟨fun h => (bounds.normals _ ((no _).mp h)).elim zn ee',
      fun h => (bounds.minorities _ (A t).property ((mi _).mp h)).elim ee' ef⟩
  have xy := ordinary (Pi.single 0 1 + Pi.single 1 1) (by decide) (by decide) (by decide)
  have z := ordinary (Pi.single 2 1) (by decide) (by decide) (by decide)
  have xz := ordinary (Pi.single 0 1 + Pi.single 2 1) (by decide) (by decide) (by decide)
  have yz := ordinary (Pi.single 1 1 + Pi.single 2 1) (by decide) (by decide) (by decide)
  have xyz := ordinary (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1) (by decide) (by decide) (by decide)
  simp only [map_add,ev,bf,be,Submodule.coe_add,ad] at xy xz yz xyz z
  change good (rd f ^^^ rd e) at xy
  have norm0 : normal s (0:Q) := fun _ => rfl
  by_cases hn : normal s e
  · have eq := (no e).mpr hn
    have nF : ¬minority s f := by
      rw [eq,(by decide : ∀ i : Fin 16, i ^^^ 0 = i) (rd f)] at xy
      exact fun m => xy.2 ((mi _).mpr m)
    have nE : ¬minority s e := by
      intro m
      have h := (mi _).mpr m
      rw [eq] at h
      exact (by decide : ¬smallMinor 0) h
    have nt : Tclass s e U := ⟨fun z => ⟨bounds.normals z,fun h => h.elim (fun a => a ▸ norm0) (fun a => a ▸ hn)⟩,
      fun z hz h => (bounds.minorities z hz h).elim (fun a => nE (a ▸ h)) (fun a => nF (a ▸ h))⟩
    refine ⟨.T,nt,?_⟩
    intro k h; cases k with
    | F => exact False.elim (nF h.2)
    | E => exact False.elim (nE h.2)
    | T => rfl
  · have full : fullDim s Q := fun w h => (bounds.normals w h).resolve_right (fun eq => hn (eq ▸ h))
    have nx : rd f ≠ 0 := fun h => fn (full f ((no f).mp h))
    have ny : rd e ≠ 0 := fun h => hn ((no e).mp h)
    have nt : ¬Tclass s e U := fun h => hn ((h.1 e).mpr (Or.inr rfl))
    rcases mask_frame (rd f) (rd e) (rd (b 2).val) nx ny xy z xz yz xyz with h|h
    · refine ⟨.F,⟨full,(mi _).mp h.1⟩,?_⟩
      intro k hk; cases k with
      | F => rfl
      | E => exact False.elim (h.2 ((mi _).mpr hk.2))
      | T => exact False.elim (nt hk)
    · refine ⟨.E,⟨full,(mi _).mp h.1⟩,?_⟩
      intro k hk; cases k with
      | F => exact False.elim (h.2 ((mi _).mpr hk.2))
      | E => rfl
      | T => exact False.elim (nt hk)
end
end Binary73.Trunk51

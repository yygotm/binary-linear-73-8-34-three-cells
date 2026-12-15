import Binary73.Chart50
import Binary73.Local50
import Binary73.Stage2Core49
namespace Binary73.Leaf50
open BinaryBasics Binary58 CodeArithmetic EightT
open scoped BigOperators Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
variable {C : BinaryCode 73} {U Q : Submodule F C}

def atU (j : Fin 73) : Module.Dual F U := (LinearMap.proj j).comp (C.subtype.comp U.subtype)
def block (l : Module.Dual F U) := Finset.univ.filter (fun j => atU j = l)
abbrev Sites := Fin 5 ↪ Fin 73
def values (s : Sites) (z : Q) : Fin 5 → F := fun k => z.val.val (s k)
def normal (s : Sites) (z : Q) := ∀ k, values s z k = values s z 0
def minority (s : Sites) (z : Q) := ones (values s z) = 1 ∨ ones (values s z) = 4



def fullDim (s : Sites) (Q : Submodule F C) := ∀ z : Q, normal s z → z=0
def Fclass (s : Sites) (f : Q) := fullDim s Q ∧ minority s f
def Eclass (s : Sites) (e : Q) := fullDim s Q ∧ minority s e
def Tclass (s : Sites) (e : Q) (U : Submodule F C) :=
  (∀ z : Q, normal s z ↔ z=0 ∨ z=e) ∧ (∀ z ∈ D U Q, ¬ minority s z)

/-- Eight odd U-functionals have class T, evaluated before any restriction to D.
    The outer word e and the unique nonzero q-zero f on D are specified on Q.
    No basis of U, D or Q and no seven-row frame are supplied. -/
structure Branch (C : BinaryCode 73) (U : Submodule F C) where
  Q : Submodule F C
  complement : IsCompl U Q
  v : U
  weight40 : wt v.val.val = 40
  e : Q
  f : Q
  outerEight : ((Intrinsic.support U)ᶜ.filter fun j => e.val.val j ≠ 0).card = 8
  eD : e ∈ D U Q
  fD : f ∈ D U Q
  fNonzero : f ≠ 0
  distinct : e ≠ f
  zeroSet : ∀ z ∈ D U Q, wt z.val.val % 4 = 0 ↔ z=0 ∨ z=f
  classified : ∀ l : Module.Dual F U, l v = 1 → ∃ s : Sites,
    Finset.univ.map s = block l ∧
    Function.Injective (fun k : Fin 5 => (atU (U:=Q) (s k))) ∧ Tclass s e U

def odd (a : Word 4 ≃ₗ[F] U) (i : Fin 8) : Module.Dual F U :=
  (Fintype.linearCombination F (bits (1+2*i.val) : Word 4)).comp a.symm.toLinearMap
theorem odd_reads (a : Word 4 ≃ₗ[F] U) (i : Fin 8) (k : Fin 4) :
    odd a i (a (Pi.single k 1)) = (bits (1+2*i.val) : Word 4) k := by simp [odd]

/-- Exactly the eight labels of the case analysis, on actual functionals of U. -/
theorem all_eight (a : Word 4 ≃ₗ[F] U) (v : U) (av : a (Pi.single 0 1) = v)
    (l : Module.Dual F U) : l v = 1 ↔ ∃! i : Fin 8, l = odd a i := by
  let y : Word 4 := fun k => l (a (Pi.single k 1))
  have decode : ∀ y : Word 4, y 0 = 1 → ∃ i : Fin 8, y = bits (1+2*i.val) ∧ ∀ j : Fin 8, y = bits (1+2*j.val) → j=i := by decide
  constructor
  · intro h
    obtain ⟨i,hi,uniq⟩ := decode y (by simpa only [y,av] using h)
    refine ⟨i,?_,?_⟩
    · ext u
      obtain ⟨x,rfl⟩ := a.surjective u
      have on (k : Fin 4) : l (a (Pi.single k 1)) = odd a i (a (Pi.single k 1)) :=
        (congrFun hi k).trans (odd_reads a i k).symm
      rw [←BinaryD26.word_eq_sum_single x,map_sum,map_sum,map_sum]
      simp only [map_smul,on]
    · intro j hj
      apply uniq
      funext k; change l _ = _
      rw [hj,odd_reads]
  · rintro ⟨i,rfl,_⟩
    rw [←av,odd_reads]
    exact (by decide : ∀ t : Fin 8, (bits (1+2*t.val) : Word 4) 0=1) i

theorem block_eq (hc : IsCompl U Q) (a : Word 4 ≃ₗ[F] U) (b : Fin 3 → D U Q) (i : Fin 8) :
    fibre (seven hc a b) i = block (odd a i) := by
  let G := seven hc a b
  ext j
  simp only [fibre,block,Finset.mem_filter, Finset.mem_univ,true_and]
  have digit (k : Fin 4) :
      (bits (column5 (five G) j).val : Word 5) (k.castLE (by decide)) =
        (atU j) (a (Pi.single k 1)) := by
    rw [column5,label_spec]
    have t : includeFive (Pi.single (k.castLE (by decide)) 1) = bits (2^k.val) :=
      (by decide : ∀ k : Fin 4, includeFive (Pi.single (k.castLE (by decide)) 1) = bits (2^k.val)) k
    change (G (includeFive (Pi.single _ 1))).val j = _
    rw [t,seven_first]; rfl
  have lookup : ∀ (x : Fin 32) (i : Fin 8), kind x = i.castSucc ↔
      ∀ k : Fin 4, (bits x.val : Word 5) (k.castLE (by decide)) = (bits (1+2*i.val) : Word 4) k := by decide
  change kind (column5 (five G) j) = i.castSucc ↔ _
  rw [lookup]
  simp_rw [digit, ←odd_reads a i]
  constructor
  · intro h
    ext u
    obtain ⟨x,rfl⟩ := a.surjective u
    rw [←BinaryD26.word_eq_sum_single x,map_sum,map_sum,map_sum]
    simp only [map_smul,h]
  · intro h k; rw [h]

private theorem polar_odd {G : Word 7 →ₗ[F] C} (fiveEach : FiveEach (five G)) (i : Fin 4) :
    dot (G (bits 1)).val (G (bits (2^i.val))).val = 0 := by
  let a : Fin 32 := ⟨2^i.val, (by decide : ∀ i : Fin 4, 2^i.val < 32) i⟩
  let hits (t : Fin 9) : Nat := if t=8 then 0 else if (1+2*t.val).testBit i.val then 1 else 0
  have localHit : ∀ (x : Fin 32), bitDot 1 x * bitDot a x = hits (kind x) :=
    (by decide : ∀ (k : Fin 4) (x : Fin 32), bitDot 1 x *
      bitDot ⟨2^k.val,(by decide : ∀ i : Fin 4, 2^i.val < 32) k⟩ x =
      (if kind x=8 then 0 else if (1+2*(kind x).val).testBit k.val then 1 else 0)) i
  have eqv : five G (bits 1) = (G (bits 1)).val := congrArg (fun w => (G w).val) include_v
  have eqi : five G (bits a.val) = (G (bits (2^i.val))).val := congrArg (fun w => (G w).val)
    ((by decide : ∀ k : Fin 4, includeFive (bits (2^k.val)) = bits (2^k.val)) i)
  have d1 (j : Fin 73) : ((G (bits 1)).val j).val * ((G (bits (2^i.val))).val j).val =
      hits (kind (column5 (five G) j)) := by
    rw [←eqv,←eqi]
    change ((five G (bits (1 : Fin 32).val)) j).val * _ = _
    rw [read_column,read_column,localHit]
  have ev : 2 ∣ 5*(∑ k : Fin 8, hits k.castSucc)+33*hits 8 :=
    (by decide : ∀ i : Fin 4, 2 ∣ 5*(∑ k : Fin 8,
      (if (1+2*k.val).testBit i.val then 1 else 0 : Nat))+33*0) i
  have hz : (∑ j, ((G (bits 1)).val j).val * ((G (bits (2^i.val))).val j).val : Nat) = _ :=
    (Finset.sum_congr rfl (fun j _ => d1 j)).trans (sum_slots _ fiveEach hits)
  have div2 : 2 ∣ ∑ j, ((G (bits 1)).val j).val * ((G (bits (2^i.val))).val j).val := by rw [hz]; exact ev
  have mod2 := (ZMod.natCast_eq_zero_iff _ _).mpr div2
  simpa only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,dot] using mod2

theorem toFrame {d : Nat} (cell : Intrinsic.Cell C U d) (br : Branch C U) :
    Nonempty (EightTFrame C U) := by
  obtain ⟨dim,dk⟩ := dimensions cell br.complement
  have vne : br.v ≠ 0 := by
    intro eq; have h := br.weight40; rw [eq] at h; simpa [wt] using h
  obtain ⟨a,av⟩ := uChart br.v vne dim
  let e : D U br.Q := ⟨br.e,br.eD⟩
  let f : D U br.Q := ⟨br.f,br.fD⟩
  have en : e ≠ 0 := by
    intro h
    have he : br.e = 0 := congrArg Subtype.val h
    have bad := br.outerEight; rw [he] at bad; simpa using bad
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup br.Q := Submodule.addCommGroup (R:=F) (M:=C) br.Q
  letI : AddCommGroup ↥(D U br.Q) := Submodule.addCommGroup (R:=F) (M:=br.Q) (D U br.Q)
  obtain ⟨b,bi,bf,be⟩ := threeChart (V:= ↥(D U br.Q)) f e (fun eq => br.fNonzero (congrArg Subtype.val eq))
    en (fun eq => br.distinct (congrArg Subtype.val eq)) dk
  let G := seven br.complement a b
  have last (i : Fin 3) : G (bits (2^(4+i.val))) = (b i).val.val := seven_last _ _ _ _
  have ht : AllT G := by
    intro i
    have vbit : odd a i br.v = 1 := by
      rw [←av,odd_reads]
      exact (by decide : ∀ t : Fin 8, (bits (1+2*t.val) : Word 4) 0 = 1) i
    obtain ⟨s,sites,_,norm,bad⟩ := br.classified _ vbit
    let rd := fun (x : D U br.Q) => values s x.val
    have balancedAt (z : D U br.Q) (n : z≠0) (diff : z≠e) : balanced (rd z) := by
      have non : ¬normal s z.val := by
        intro h; rcases (norm _).mp h with h|h
        · exact n (Subtype.ext h)
        · exact diff (Subtype.ext h)
      exact is_balanced non (fun h => bad _ z.property (Or.inl h)) (fun h => bad _ z.property (Or.inr h))
    have calcNe (r : Word 3) (rn : r≠0) (re : r≠Pi.single 1 1) :
        Fintype.linearCombination F b r ≠ 0 ∧ Fintype.linearCombination F b r ≠ e := by
      constructor
      · exact fun h => rn (bi.fintypeLinearCombination_injective (h.trans (map_zero _).symm))
      · intro h; apply re; apply bi.fintypeLinearCombination_injective
        simpa only [Fintype.linearCombination_apply_single,one_smul,be] using h
    have both (r : Word 3) (rn : r≠0) (re : r≠Pi.single 1 1) :=
      balancedAt _ (calcNe r rn re).1 (calcNe r rn re).2
    have b0 := both (Pi.single 0 1) (by decide) (by decide)
    have b2 := both (Pi.single 2 1) (by decide) (by decide)
    have b02 := both (Pi.single 0 1 + Pi.single 2 1) (by decide) (by decide)
    simp only [map_add,Fintype.linearCombination_apply_single,one_smul] at b0 b2 b02
    have constE : ∀ j, rd (b 1) j = rd (b 1) 0 := by
      rw [be]; exact (norm br.e).mpr (Or.inr rfl)
    obtain ⟨p,hp⟩ := restrict_phase (rd (b 0)) (rd (b 1)) (rd (b 2)) constE b0 b2 b02
    refine ⟨p,?_⟩
    change (fibre (seven br.complement a b) i).val.map _ = _
    rw [block_eq,←sites]
    change (Finset.univ.val.map s).map (phase G) = _
    rw [Multiset.map_map,Fin.univ_val_map]
    have ph : (phase G ∘ s) = fun j => phaseCode (![rd (b 0) j, rd (b 1) j,rd (b 2) j] : Word 3) := by
      funext j
      simp only [Function.comp_apply,phase,show G (bits 16) = _ from last 0,show G (bits 32) = _ from last 1,show G (bits 64) = _ from last 2]
      rfl
    rw [ph]; exact hp
  have su := seven_span br.complement a b
  have vm : G (bits 1) ∈ U := by rw [show G (bits 1) = _ from seven_first br.complement a b 0]; exact Subtype.property _
  have vk : G (bits 1) ∈ Intrinsic.radical U := by
    refine ⟨vm,?_⟩
    change Intrinsic.evalOn U (G (bits 1)) = 0
    ext x
    let target : C →ₗ[F] F := {
      toFun y := dot (G (bits 1)).val y.val
      map_add' x y := dot_add_right _ _ _
      map_smul' r x := by rcases (by decide : ∀ r : F, r=0 ∨ r=1) r with rfl|rfl <;> simp [dot] }
    have le : U ≤ target.ker := by
      rw [←su]; apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact polar_odd (extract_flat ht).1 k
    exact le x.property
  have ek : ∀ k : Intrinsic.radical U, dot (G (bits 32)).val k.val.val = 0 := by
    rw [show G (bits 32) = _ from last 1,be]
    have eq : Intrinsic.evalOn (Intrinsic.radical U) br.e.val = 0 := br.eD
    exact fun k => DFunLike.congr_fun eq k
  exact ⟨⟨G,seven_inj br.complement a bi,su,vk,ek,ht⟩⟩

theorem excludes_classified (cell : Intrinsic.Cell C U 34) : ¬Nonempty (Branch C U) :=
  fun ⟨br⟩ => excludes_leaf008 cell (toFrame cell br)
end
end Binary73.Leaf50
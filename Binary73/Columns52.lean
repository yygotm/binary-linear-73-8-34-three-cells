import Binary73.Keys52
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

def dir (b : Word 3 ≃ₗ[F] D U Q) (i : Fin 8) : Q := (b (bits i.val)).val
def enum3 : Fin 8 ≃ Word 3 := Equiv.ofBijective (fun i => bits i.val)
  ⟨by decide +kernel,by decide +kernel⟩

theorem dir_xor (b : Word 3 ≃ₗ[F] D U Q) (i j : Fin 8) :
    dir b (i^^^j)=dir b i+dir b j := by
  have eq := (by decide +kernel : ∀ i j : Fin 8,(bits (i^^^j).val : Word 3)=bits i.val+bits j.val) i j
  unfold dir; rw [eq,map_add]; rfl
theorem dir_inj (b : Word 3 ≃ₗ[F] D U Q) : Function.Injective (dir b) :=
  fun _ _ h => enum3.injective (b.injective (Subtype.ext h))

def masksAt (A B G : Mask) (z : Fin 8) : Mask :=
  (![0,A,B,A^^^B,G,A^^^G,B^^^G,A^^^B^^^G] : Fin 8 → Mask) z

def eval3 (j z : Fin 8) : F := dot (bits j.val : Word 3) (bits z.val)
def labForm (ch : Chart C U) (l : Label) : Module.Dual F U := (lin l).comp ch.a.symm.toLinearMap
theorem labForm_val (ch : Chart C U) (l j : Label) : labForm ch l (param ch.a j)=bit l j := by
  change lin l (ch.a.symm (ch.a (smallWord j)))=_
  rw [ch.a.symm_apply_apply,lin_dot]; rfl

-- All physical slots use the same linear change of lifts.  For small blocks
-- take its dual, so that columns for different z cannot be chosen independently.
def smallShift (s : Fin 8 → Sites) (l : Label) : Module.Dual F Q :=
  bit l 1 • point (s 0) + bit l 2 • (point (s 0)+point (s 1))
theorem smallShift_val (s : Fin 8 → Sites) (l : Label) (z : Q) :
    smallShift s l z = bit l (shift s z) := by
  simp only [smallShift,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,shift]
  exact (by decide +kernel : ∀ (l : Label) (a b : F),bit l 1*a+bit l 2*(a+b)=bit l (gauge a b)) _ _ _

def modelPoint (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (l : Label) (j : Fin 73) : Fin 8 :=
  enum3.symm (fun i => ((atU (U:=Q) j + smallShift (Q:=Q) s l) : Module.Dual F Q) (b (Pi.single i 1)).val)

theorem modelPoint_val (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (l : Label) (j : Fin 73) (z : Fin 8) :
    eval3 (modelPoint s b l j) z=(dir b z).val.val j + bit l (shift s (dir b z)) := by
  let d := ((atU (U:=Q) j+smallShift s l).comp (D U Q).subtype).comp b.toLinearMap
  have key : (bits (modelPoint s b l j).val : Word 3) = fun i => d (Pi.single i 1) := enum3.apply_symm_apply _
  have val : dot (bits (modelPoint s b l j).val : Word 3) (bits z.val) = d (bits z.val) := by
    conv_rhs => rw [←BinaryD26.word_eq_sum_single (bits z.val : Word 3),map_sum]
    simp only [dot,key,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  change dot _ _ = _
  rw [val]
  change _+smallShift s l (dir b z)=_
  rw [smallShift_val]; rfl

def cardinal (l : Label) : Nat := if l=0 then 8 else if bit l 1=1 then 5 else if bit l 2=1 then 4 else 3
def blockSize (ch : Chart C U) (l : Label) := block (labForm ch l)
def fullRow (q : F) (k : Label → Nat) (j : Label) : ℤ := 34+2*alpha q 0 j+4*k j
def spectral (q : F) (k : Label → Nat) (l : Label) : ℤ := hat (fun j => 73-2*fullRow q k j) l

theorem even_block_coverage (p : Parent C U) (ch : Chart C U) (hc : IsCompl U Q) (al : Aligned U Q)
    (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (l : Label) :
    ∃ pts : Fin (cardinal l) → Fin 8, ∀ i : Fin 8, dir b i≠0 →
      spectral (qbit (dir b i).val.val) (row ch s (dir b i)) l =
        16*∑ j,sign (eval3 (pts j) i) := by
  let S := blockSize ch l
  have card : S.card=cardinal l := physical_block_table p ch _ l (labForm_val ch l)
  let order := S.equivFinOfCardEq card
  refine ⟨fun j => modelPoint s b l (order.symm j).val,?_⟩
  intro i nz
  let z := dir b i
  let v := shift s z
  have hz : z∈D U Q := (b (bits i.val)).property
  have ws := weight_split p ch hc z nz 0 (orthogonal_phase p ch z.val (al z hz))
  have invariant : ∀ (q : F) (j : Label) (a d : F), alpha q 0 (j^^^gauge a d)=alpha q 0 j := by decide +kernel
  have split (u : Label) : fullRow (qbit z.val.val) (row ch s z) u =
      wt (z.val.val+(param ch.a (u^^^v)).val.val) := by
    rw [ws,show alpha (qbit z.val.val) 0 (u^^^v)=alpha (qbit z.val.val) 0 u from invariant _ _ _ _]; rfl
  have raw := walsh_index p ch z.val (labForm ch l) l (labForm_val ch l)
  have hsh := hat_shift (fun j => 73-2*(wt (z.val.val+(param ch.a j).val.val):ℤ)) v l
  change hat (fun j => 73-2*fullRow (qbit z.val.val) (row ch s z) j) l = _
  simp_rw [split]
  rw [hsh]
  change sign (bit l v) * (∑ i,(73-2*(wt (z.val.val+(param ch.a i).val.val):ℤ))*sign (bit l i))=_
  rw [raw]
  have sumPts := order.symm.sum_comp (fun t : S => sign (eval3 (modelPoint s b l t.val) i))
  rw [sumPts]
  have coeSum (g : Fin 73 → ℤ) : (∑ j : S,g j.val)=∑ j ∈ S,g j := Finset.sum_coe_sort S g
  rw [coeSum (fun j => sign (eval3 (modelPoint s b l j) i))]
  simp_rw [modelPoint_val,sign_add]
  change sign (bit l v)*(16*∑ j ∈ S,sign (z.val.val j)) = 16*∑ j ∈ S,sign (z.val.val j)*sign (bit l v)
  rw [←Finset.sum_mul]; ring

-- The same three labelled truth tables supply every one of the six rows.
structure Key (A B G : Mask) : Prop where
  admissible : validMask A ∧ validMask B ∧ validMask G
  compatible : ∀ l : Label,l≠0 → bit l 1=0 → ∃ pts : Fin (cardinal l) → Fin 8,
    ∀ z : Fin 8,2≤z.val → ∃ slot : Fin 9,
      let k := ordinaryAt (masksAt A B G z) slot
      (∑ j,k j)=4 ∧ spectral 1 k l=16*∑ j, sign (eval3 (pts j) z)

theorem physical_masks (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) :
    ∃ (ch : Chart C U) (s : Fin 8 → Sites) (b : Word 3 ≃ₗ[F] D U Q) (A B G : Mask),
      dir b 1=e ∧ OddData ch e s ∧ Key A B G ∧
      (∀ i,mask s (dir b i)=masksAt A B G i) := by
  obtain ⟨ch⟩ := chart_exists (cell_iff.mp cell).1
  obtain ⟨s,od⟩ := physical_odd_data cell h ch
  obtain ⟨b,be⟩ := dchart cell h
  let Z := dir b
  have z0 : Z 0=0 := by change (b (bits 0)).val=0; rw [show (bits 0 : Word 3)=0 by decide,map_zero]; rfl
  have z1 : Z 1=e := by change (b (bits 1)).val=e; rw [show (bits 1 : Word 3)=Pi.single 0 1 by decide]; exact be
  have nz (i : Fin 8) (h : (2 : Nat) ≤ i.1) : Z i≠0 := fun eq => by
    have hi := dir_inj b (eq.trans z0.symm); have := congrArg Fin.val hi; change i.val=0 at this; omega
  have ne (i : Fin 8) (h : (2 : Nat) ≤ i.1) : Z i≠e := fun eq => by
    have hi := dir_inj b (eq.trans z1.symm); have := congrArg Fin.val hi; change i.val=1 at this; omega
  let M (i : Fin 8) := mask s (Z i)
  have X (i j : Fin 8) : M (i^^^j)=M i^^^M j := by unfold M Z; rw [dir_xor,mask_add]
  have X0 : M 0=0 := by apply cube.injective; rw [show cube 0=0 by decide]; funext j; change (bits (M 0).val : Word 8) j=0; rw [show M 0=mask s (Z 0) from rfl,decode_mask,z0,map_zero]
  have table (i : Fin 8) : M i=masksAt (M 1) (M 2) (M 4) i := by
    fin_cases i
    · exact X0
    · rfl
    · rfl
    · exact X 1 2
    · rfl
    · exact X 1 4
    · exact X 2 4
    · exact (X 3 4).trans (congrArg (fun m : Mask => m^^^M 4) (X 1 2))
  have good (i : Fin 8) (hi : (2 : Nat) ≤ i.1) := mask_even s (Z i) ch od (b (bits i.val)).property (nz i hi) (ne i hi)
  have goodA : validMask (M 1) := by
    have a := good 2 (by decide); have d := good 3 (by decide)
    change validMask (M 2) at a; change validMask (M 3) at d
    have id : M 1=M 2^^^M 3 := (X 2 3)
    rw [id]
    exact (by decide +kernel : ∀ i j : Mask,validMask i → validMask j → validMask (i^^^j)) _ _ a d
  refine ⟨ch,s,b,M 1,M 2,M 4,z1,od,⟨⟨goodA,good 2 (by decide),good 4 (by decide)⟩,?_⟩,table⟩
  intro l _ _
  obtain ⟨pts,sp⟩ := even_block_coverage (cell_iff.mp cell).1 ch h.comp h.aligned s b l
  refine ⟨pts,?_⟩
  intro i hi
  have zd := (b (bits i.val)).property
  have q : qbit (Z i).val.val=1 := (by decide : ∀ t : F,t≠0 → t=1) _
    (fun eq => ((h.zeros (Z i) zd).mp ((qzero (cell_iff.mp cell).1 (Z i).val).mp eq)).elim (nz i hi) (ne i hi))
  have total := od.ordinaryMass _ zd (nz i hi) (ne i hi)
  obtain ⟨sl,rs⟩ := ordinary_coverage (row ch s (Z i)) (M i) (good i hi) total
    (fun t => by change _= -2*sign ((bits (mask s (Z i)).val : Word 8) t); rw [decode_mask]; exact od.ordinary _ zd (nz i hi) (ne i hi) t)
  rw [table] at rs
  refine ⟨sl,rs ▸ total,?_⟩
  have H := sp i (nz i hi)
  change spectral (qbit (Z i).val.val) (row ch s (Z i)) l=_ at H
  rwa [q,rs] at H
end
end Binary73.Coincident52

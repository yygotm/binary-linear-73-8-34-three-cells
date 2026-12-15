import Binary73.RawEightT49
import Binary73.Packing49
namespace Binary73.EightT
open BinaryBasics Binary58 CodeArithmetic Boundary
open scoped BigOperators

/-- Only distance on U is assumed when extracting a positive physical certificate. -/
def LowerU {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) :=
  ∀ a : Fin 32, 0 < a.val → a.val < 16 → 34 ≤ wt (five G (bits a.val))

theorem short_translate {C : BinaryCode 73} {U : Submodule F C}
    (G : Word 7 →ₗ[F] C) (inj : Function.Injective G)
    (vK : G (bits 1) ∈ Intrinsic.radical U)
    (eD : ∀ k : Intrinsic.radical U, dot (G (bits 32)).val k.val.val = 0)
    (ht : AllT G) (hU : LowerU G) :
    ∃ a : Fin 32, 16 ≤ a.val ∧ 0 < wt (five G (bits a.val)) ∧ wt (five G (bits a.val)) < 34 := by
  obtain ⟨hh,b,hf⟩ := extract_flat ht
  have g_inj : Function.Injective (five G) :=
    Subtype.val_injective.comp (inj.comp includeFive_injective)
  have ep : 2 ∣ ∑ j, (five G (bits 1) j).val * (five G (bits 16) j).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sum]
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
    have hv : five G (bits 1) = (G (bits 1)).val := congrArg (fun w => (G w).val) include_v
    have he : five G (bits 16) = (G (bits 32)).val := congrArg (fun w => (G w).val) include_e
    rw [hv,he]
    simpa only [dot,mul_comm] using eD ⟨G (bits 1),vK⟩
  by_contra! high
  apply excludes_flat (five G) g_inj hh hf ep
  rintro z ⟨x,rfl⟩ ne
  let a := label x
  have ha : (bits a.val : Word 5) = x := label_spec x
  have nz : 0 < wt (five G x) := Nat.pos_of_ne_zero (fun h => ne (hammingNorm_eq_zero.mp h))
  change 34 ≤ wt (five G x)
  by_cases h : 16 ≤ a.val
  · rw [←ha] at nz ⊢
    exact high a h nz
  · have a0 : 0 < a.val := by
      by_contra! zero
      have hz : a.val=0 := by omega
      have x0 : x=0 := by rw [←ha,hz]; funext i; simp [bits]
      exact ne (x0 ▸ (five G).map_zero)
    rw [←ha]
    exact hU a a0 (by omega)

def natLabel7 (w : Word 7) : Nat := ∑ i, (w i).val*2^i.val
theorem label7_bits : ∀ w : Word 7, (bits (natLabel7 w) : Word 7) = w := by decide +kernel
def rowsOf {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) (i : Fin 7) :=
  (G (Pi.single i 1)).val
def physical {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) :=
  packLabels (List.ofFn (fun j => natLabel7 (col (rowsOf G) j)))
theorem physical_rows {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) (i : Fin 7) :
    decoded (physical G) i = rowsOf G i := by
  funext j
  have hh := decoded_labels (js:=List.ofFn (fun j => natLabel7 (col (rowsOf G) j))) (by simp) j
  simp only [List.getElem_ofFn,label7_bits] at hh
  exact congrFun hh i

theorem combine_sum (n p a : Nat) :
    (bits (combine n p a) : Word 73) =
      ∑ i : Fin n, (bits a : Word n) i • (bits (blockAt p i.val) : Word 73) := by
  induction n generalizing p a with
  | zero =>
    change (bits 0 : Word 73) = _
    funext i
    simp [bits]
  | succ n ih =>
    rw [combine,bits_xor,ih,Fin.sum_univ_succ]
    congr 1
    · cases h : a.testBit 0 <;> simp [h,bits,blockAt]
      funext i
      simp [bits]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [bits,Fin.val_succ,blockAt,Nat.testBit_succ]

theorem physical_combine {C : BinaryCode 73} (G : Word 7 →ₗ[F] C) (a : Nat) :
    (bits (combine 7 (physical G) a) : Word 73) = (G (bits a)).val := by
  rw [combine_sum]
  have body (i : Fin 7) : (bits (blockAt (physical G) i.val) : Word 73) = rowsOf G i := physical_rows G i
  simp only [body]
  let g := C.subtype.comp G
  change _ = g (bits a)
  conv_rhs => rw [← BinaryD26.word_eq_sum_single (bits a : Word 7),map_sum]
  simp [g,rowsOf]

/-- Compute the seven rows in the input order. There is no archive-membership premise. -/
theorem physical_certificate {C : BinaryCode 73} {U : Submodule F C} (G : Word 7 →ₗ[F] C)
    (inj : Function.Injective G) (vK : G (bits 1) ∈ Intrinsic.radical U)
    (eD : ∀ k : Intrinsic.radical U, dot (G (bits 32)).val k.val.val = 0)
    (ht : AllT G) (hu : LowerU G) :
    ∃ r : Row, r.packed = physical G ∧ carries C 7 r.packed ∧ ok r = true := by
  obtain ⟨a,ha,hpos,hlo⟩ := short_translate G inj vK eD ht hu
  let c := 32+a.val%16
  have hmap : includeFive (bits a.val) = bits c :=
    (by decide +kernel : ∀ t : Fin 32, 16≤t.val →
      includeFive (bits t.val) = bits (32+t.val%16)) a ha
  have hword : five G (bits a.val) = (G (bits c)).val := congrArg (fun w => (G w).val) hmap
  refine ⟨⟨physical G,c,wt (five G (bits a.val))⟩,rfl,?_,?_⟩
  · apply (carries_iff_rows _ _ _).2
    intro i
    change decoded (physical G) i ∈ C
    rw [physical_rows]
    exact (G _).property
  · have wh : countBits 73 (combine 7 (physical G) c) = wt (five G (bits a.val)) := by
      rw [←countBits_spec,physical_combine,hword]
    have range : 32 ≤ c ∧ c < 48 := by dsimp [c]; omega
    simp [ok, hpos,hlo,wh,range.1,range.2]

/-- A fixed finite extraction algorithm on the actual seven rows: test at most 16 messages. -/
def selectPhysical : List Nat → Nat → Option Row
  | [],_ => none
  | c::cs,p =>
    let r : Row := ⟨p,c,countBits 73 (combine 7 p c)⟩
    if ok r then some r else selectPhysical cs p

theorem select_complete (cs : List Nat) (p : Nat)
    (h : ∃ r : Row, r.packed=p ∧ r.c∈cs ∧ ok r=true) :
    ∃ r, selectPhysical cs p = some r ∧ r.packed=p ∧ ok r=true := by
  induction cs with
  | nil => obtain ⟨r,_,hc,_⟩ := h; simp at hc
  | cons c cs ih =>
    let cand : Row := ⟨p,c,countBits 73 (combine 7 p c)⟩
    by_cases ht : ok cand = true
    · exact ⟨cand,by change (if ok cand then some cand else _) = _; simp [ht],rfl,ht⟩
    · obtain ⟨r,hp,hm,hr⟩ := h
      have notFirst : r.c ≠ c := by
        intro he
        have hew : countBits 73 (combine 7 r.packed r.c) = r.w := by
          have zz := hr
          simp only [ok,Bool.and_eq_true,beq_iff_eq] at zz
          exact zz.2
        have same : r = cand := by
          cases r with
          | mk p₁ c₁ w₁ =>
            change p₁=p at hp
            change c₁=c at he
            change countBits 73 (combine 7 p₁ c₁)=w₁ at hew
            subst p₁; subst c₁; subst w₁
            rfl
        exact ht (same ▸ hr)
      obtain ⟨t,hh,hp',ht'⟩ := ih ⟨r,hp,(List.mem_cons.mp hm).resolve_left notFirst,hr⟩
      exact ⟨t,by change (if ok cand then some cand else _) = _; simp [ht,hh],hp',ht'⟩

theorem compute_physical_certificate {C : BinaryCode 73} {U : Submodule F C} (G : Word 7 →ₗ[F] C)
    (inj : Function.Injective G) (vK : G (bits 1) ∈ Intrinsic.radical U)
    (eD : ∀ k : Intrinsic.radical U, dot (G (bits 32)).val k.val.val = 0)
    (ht : AllT G) (hu : LowerU G) :
    ∃ r, selectPhysical (List.range' 32 16) (physical G) = some r ∧
        carries C 7 r.packed ∧ ok r=true := by
  obtain ⟨r,hp,hc,hr⟩ := physical_certificate G inj vK eD ht hu
  have lohi := hr
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at lohi
  have hm : r.c ∈ List.range' 32 16 := by
    exact List.mem_range'.mpr ⟨r.c-32,by omega,by omega⟩
  obtain ⟨s,hs,sp,ho⟩ := select_complete _ _ ⟨r,hp,hm,hr⟩
  exact ⟨s,hs,by simpa only [sp,hp] using hc,ho⟩

theorem excludes_physical {C : BinaryCode 73} {U : Submodule F C} (G : Word 7 →ₗ[F] C)
    (inj : Function.Injective G) (vK : G (bits 1) ∈ Intrinsic.radical U)
    (eD : ∀ k : Intrinsic.radical U, dot (G (bits 32)).val k.val.val = 0)
    (ht : AllT G) (hd : HasMinDistanceAtLeast C 34) : False := by
  have hu : LowerU G := by
    intro a ha _
    have ne : (bits a.val : Word 5) ≠ 0 := bits_nonzero a (by intro z; subst a; simp at ha)
    have inj5 : Function.Injective (five G) := Subtype.val_injective.comp (inj.comp includeFive_injective)
    exact hd _ (G _).property (fun eq => ne (inj5 (eq.trans (five G).map_zero.symm)))
  obtain ⟨r,_,hcarry,hvalid⟩ := compute_physical_certificate G inj vK eD ht hu
  exact excludes r hvalid C hcarry hd

#print axioms Binary73.EightT.short_translate
#print axioms Binary73.EightT.physical_certificate
#print axioms Binary73.EightT.compute_physical_certificate
#print axioms Binary73.EightT.excludes_physical
end Binary73.EightT

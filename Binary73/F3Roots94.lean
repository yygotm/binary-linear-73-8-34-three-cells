import Binary73.F3Frame94

namespace Binary73.F3T4
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F3Std93 F3Bridge93 F3Rows93 F3Point93 F3Diff93 F3Columns93 F3EPairs93
open F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3ERows93 F3Outer93 F3Cache93
open F3T5 (atIndex exists_index atRow atMask keyOf Key domainBits emptySlot eVectors)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

open F4T1 (Box Holds uLine linesOf weightAt Frame one_shape)
open F4T2 (jointFail no_joint)

/- Keep the actual column witnesses throughout the projection. This is
   the same narrowing argument with the F=3 cache and F=3 rows. -/
def accepts (ds ns : Fin 7 → ℕ) (t : Fin 7) (w : RowData) : Bool :=
  (List.finRange 7).all fun i =>
    decide ((ds i &&& bucket i 1 (ns i) &&& bucket i t (w.counts i)) ≠ 0)

def narrowBox (kf ke : List ℕ) (ds ns : Fin 7 → ℕ) (mask : Fin 7 → Fin 256) : Box :=
  Fin.cases [uLine] fun t =>
    if t = 0 then [kf] else if t = 1 then [ke] else
      ((ordinaryPool (mask t)).filter (accepts ds ns t)).map RowData.values

theorem narrow_holds {rs : Rows} {mask : Fin 7 → Fin 256} {r : Picks}
    (agree : ∀ t, Agrees r t (rs t))
    (pool : ∀ t ∈ ordinaryZ, rs t ∈ poolsFor mask t) :
    Holds (narrowBox (rs 0).values (rs 1).values (domainBits (rs 0).counts mask)
      (rs 1).counts mask) (rewrap rs) := by
  have rows (t : Fin 7) (ht : t ∈ ordinaryZ) : rs t ∈ ordinaryPool (mask t) := by
    have q := pool t ht
    rw [pool_at mask t ht] at q
    exact q
  have hit (i t : Fin 7) : (bucket i t ((rs t).counts i)).testBit (r i).val = true :=
    bucket_hit i t _ (r i) ((mem_matchRegion (smallSize i) t ((rs t).counts i) (r i)).mp (agree t i))
  have dirB (i t : Fin 7) (ht : t ∈ ordinaryZ) :
      (dirBits i t (mask t)).testBit (r i).val = true :=
    dir_hit i t _ (r i) (rows t ht) ((mem_matchRegion (smallSize i) t ((rs t).counts i) (r i)).mp (agree t i))
  have dsB (i : Fin 7) : (domainBits (rs 0).counts mask i).testBit (r i).val = true := by
    simp [domainBits,Nat.testBit_and,hit i 0,dirB i 2 (by decide),dirB i 3 (by decide),
      dirB i 4 (by decide),dirB i 5 (by decide),dirB i 6 (by decide)]
  intro u
  cases u using Fin.cases with
  | zero => exact List.mem_singleton.mpr rfl
  | succ t =>
    change (rs t).values ∈ (if t = 0 then [(rs 0).values] else if t = 1 then
        [(rs 1).values] else ((ordinaryPool (mask t)).filter
        (accepts (domainBits (rs 0).counts mask) (rs 1).counts t)).map RowData.values)
    by_cases a : t = 0
    · subst t; rw [if_pos rfl]; exact List.mem_singleton.mpr rfl
    rw [if_neg a]
    by_cases b : t = 1
    · subst t; rw [if_pos rfl]; exact List.mem_singleton.mpr rfl
    rw [if_neg b]
    have ht := (by decide : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → j ∈ ordinaryZ) t a b
    refine List.mem_map.mpr ⟨rs t,List.mem_filter.mpr ⟨rows t ht,?_⟩,rfl⟩
    unfold accepts
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    intro hz
    have test := congrArg (fun n : ℕ => n.testBit (r i).val) hz
    simp [Nat.testBit_and,dsB i,hit i 1,hit i t] at test


def seven (xs : List ℕ) (i : Fin 7) : ℕ := (xs[i.val]?).getD 0

theorem seven_exact (ns : Fin 7 → ℕ) : seven (List.ofFn ns) = ns := by
  funext i
  rw [seven,List.getElem?_ofFn,dif_pos i.isLt] <;> rfl

def boxOf (q : Entry) : Box :=
  let mask := maskAt q.a q.b q.d
  narrowBox q.kf q.ke (domainBits (seven q.nf) mask) (seven q.ns) mask

/-- Even after keeping only the necessary
    column restrictions there is just one row in each box slot. -/
theorem singletons :
    ∀ s : Fin 8, (boxOf (entryAt 0) s).length = 1 ∧
      (boxOf (entryAt 192) s).length = 1 := by decide +kernel

/-- The two different C masks cannot be collapsed using the e row. -/
theorem different_rows :
    boxOf (entryAt 0) 4 ≠ boxOf (entryAt 192) 4 := by decide +kernel

/-- Shape 0 is K itself, an extra plane in the seven-plane cover.
    A repeated offset is the one-word test counted twice. -/
def offsets (s : Fin 7) : Label × Label :=
  (![ (2,2), (2,2), (0,0), (2,2), (1,2), (2,2), (0,2) ] :
    Fin 7 → Label × Label) s

def testRoot (q : Entry) (s : Fin 7) : Bool :=
  let a := (offsets s).1
  let b := (offsets s).2
  jointFail (boxOf q) (1,a) (1,b) (weightAt 1 q.kf a) (weightAt 1 q.kf b) s

theorem roots_left : ∀ s : Fin 7, testRoot (entryAt 0) s = true := by decide +kernel
theorem roots_right : ∀ s : Fin 7, testRoot (entryAt 192) s = true := by decide +kernel

theorem all_roots (q : Entry) (h : q ∈ survivors) (s : Fin 7) : testRoot q s = true := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact roots_left s
  · exact roots_right s

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C}
variable {ch : Chart C U} {pos : Position C U} {pts : Fin 8 → Word 4}
variable {v h o : Label} {M : Word 4 ≃ₗ[F] Word 4}
variable {fam : Family pos ch} {P : Placement pts} {idx : Fin 8 ≃ Fin 8}
variable {bD : Word 3 ≃ₗ[F] D U pos.Q} {ρ γ σ : D U pos.Q →ₗ[F] Word 4}



theorem actual_holds (c : OptionRows fam P v h o M idx bD ρ γ σ) (keep : Retained c) :
    Holds (boxOf (realEntry c)) (rewrap (physicalRows c)) := by
  obtain ⟨r,_,agree⟩ := keep.columns
  let mask := maskAt (realEntry c).a (realEntry c).b (realEntry c).d
  have cover := narrow_holds (rs := physicalRows c) (mask := mask) (r := r)
    agree keep.ordinaryRows
  simp only [boxOf,realEntry,seven_exact]
  exact cover

/-- Both words, every local product and the radical belong to W.
    The addresses are chosen only after obtaining its radical. -/
theorem reject_frame (heavy : Heavy71) (p : Parent C U)
    (c : OptionRows fam P v h o M idx bD ρ γ σ) (keep : Retained c)
    (W : Frame pos ch (rewrap (physicalRows c))) : False := by
  obtain ⟨s,hs⟩ := one_shape p W
  let a := (offsets s).1
  let b := (offsets s).2
  have safe := no_joint heavy p W (actual_holds c keep) s hs (1,a) (1,b)
    rfl (show (1 : Fin 8) ≠ 0 by decide)
  rw [W.readW,W.readW] at safe
  exact safe (all_roots (realEntry c) keep.listed s)

#check narrow_holds
#check seven_exact
#check singletons
#check different_rows
#check roots_left
#check roots_right
#check all_roots
#check actual_holds
#check reject_frame
#print axioms narrow_holds
#print axioms seven_exact
#print axioms singletons
#print axioms different_rows
#print axioms roots_left
#print axioms roots_right
#print axioms all_roots
#print axioms actual_holds
#print axioms reject_frame

end
end Binary73.F3T4

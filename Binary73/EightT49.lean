import Binary73.BitRows
import BinaryD26.ParityCheck

namespace Binary73.EightT
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators

/-- Message and column order: v, three other generators of U, then e. -/
def bitDot (a x : Fin 32) := countBits 5 (a.val &&& x.val) % 2
def oddCol (b : Fin 256) (i : Nat) : Fin 32 :=
  ⟨1+2*(i%8)+(if b.val.testBit i then 16 else 0), by split <;> omega⟩

/-- One affine translate, or four translates and their three differences modulo v. -/
def demands : Array (List (Fin 32)) := #[
  [16],
  [0],
  [0],
  [16,21,25,29,4,8,12],
  [0],
  [16,19,25,27,2,8,10],
  [16,22,25,30,6,8,14],
  [0],
  [0],
  [16,23,25,31,6,8,14],
  [16,18,25,26,2,8,10],
  [0],
  [16,20,25,28,4,8,12],
  [0],
  [0],
  [25],
  [0],
  [16,19,21,23,2,4,6],
  [16,21,26,30,4,10,14],
  [0],
  [16,19,28,30,2,12,14],
  [0],
  [0],
  [19,21,25,30,6,10,12],
  [16,23,26,28,6,10,12],
  [0],
  [0],
  [21,23,25,26,2,12,14],
  [0],
  [19,23,25,28,4,10,14],
  [25,26,28,30,2,4,6],
  [0],
  [0],
  [16,21,27,31,4,10,14],
  [16,18,21,22,2,4,6],
  [0],
  [16,22,27,28,6,10,12],
  [0],
  [0],
  [21,22,25,27,2,12,14],
  [16,18,28,31,2,12,14],
  [0],
  [0],
  [18,21,25,31,6,10,12],
  [0],
  [25,27,28,31,2,4,6],
  [18,22,25,28,4,10,14],
  [0],
  [16,21,24,28,4,8,12],
  [0],
  [0],
  [21],
  [0],
  [19,21,27,28,6,8,14],
  [21,22,28,30,2,8,10],
  [0],
  [0],
  [21,23,28,31,2,8,10],
  [18,21,26,28,6,8,14],
  [0],
  [28],
  [0],
  [0],
  [17,21,25,28,4,8,12],
  [0],
  [16,19,29,31,2,12,14],
  [16,22,26,29,6,10,12],
  [0],
  [16,19,20,22,2,4,6],
  [0],
  [0],
  [19,22,25,29,4,10,14],
  [16,20,26,31,4,10,14],
  [0],
  [0],
  [25,26,29,31,2,4,6],
  [0],
  [19,20,25,31,6,10,12],
  [20,22,25,26,2,12,14],
  [0],
  [16,19,24,26,2,8,10],
  [0],
  [0],
  [19,21,26,29,6,8,14],
  [0],
  [19],
  [19,22,26,30,4,8,12],
  [0],
  [0],
  [19,23,26,31,4,8,12],
  [26],
  [0],
  [19,20,26,28,6,8,14],
  [0],
  [0],
  [17,19,25,26,2,8,10],
  [16,22,24,31,6,8,14],
  [0],
  [0],
  [21,22,29,31,2,8,10],
  [0],
  [19,22,27,31,4,8,12],
  [22],
  [0],
  [0],
  [31],
  [18,22,26,31,4,8,12],
  [0],
  [20,22,28,31,2,8,10],
  [0],
  [0],
  [17,22,25,31,6,8,14],
  [0],
  [19,21,24,31,6,10,12],
  [21,22,24,26,2,12,14],
  [0],
  [19,22,24,28,4,10,14],
  [0],
  [0],
  [17,19,21,22,2,4,6],
  [24,26,28,31,2,4,6],
  [0],
  [0],
  [17,21,26,31,4,10,14],
  [0],
  [17,19,28,31,2,12,14],
  [17,22,26,28,6,10,12],
  [0],
  [0],
  [16,23,27,29,6,10,12],
  [16,18,29,30,2,12,14],
  [0],
  [16,20,27,30,4,10,14],
  [0],
  [0],
  [25,27,29,30,2,4,6],
  [16,18,20,23,2,4,6],
  [0],
  [0],
  [18,23,25,29,4,10,14],
  [0],
  [20,23,25,27,2,12,14],
  [18,20,25,30,6,10,12],
  [0],
  [16,23,24,30,6,8,14],
  [0],
  [0],
  [21,23,29,30,2,8,10],
  [0],
  [19,23,27,30,4,8,12],
  [30],
  [0],
  [0],
  [23],
  [18,23,26,30,4,8,12],
  [0],
  [20,23,28,30,2,8,10],
  [0],
  [0],
  [17,23,25,30,6,8,14],
  [16,18,24,27,2,8,10],
  [0],
  [0],
  [18,21,27,29,6,8,14],
  [0],
  [27],
  [18,22,27,30,4,8,12],
  [0],
  [0],
  [18,23,27,31,4,8,12],
  [18],
  [0],
  [18,20,27,28,6,8,14],
  [0],
  [0],
  [17,18,25,27,2,8,10],
  [0],
  [21,23,24,27,2,12,14],
  [18,21,24,30,6,10,12],
  [0],
  [24,27,28,30,2,4,6],
  [0],
  [0],
  [17,21,27,30,4,10,14],
  [18,23,24,28,4,10,14],
  [0],
  [0],
  [17,18,21,23,2,4,6],
  [0],
  [17,23,27,28,6,10,12],
  [17,18,28,30,2,12,14],
  [0],
  [16,20,24,29,4,8,12],
  [0],
  [0],
  [29],
  [0],
  [19,20,27,29,6,8,14],
  [20,22,29,30,2,8,10],
  [0],
  [0],
  [20,23,29,31,2,8,10],
  [18,20,26,29,6,8,14],
  [0],
  [20],
  [0],
  [0],
  [17,20,25,29,4,8,12],
  [0],
  [19,23,24,29,4,10,14],
  [24,26,29,30,2,4,6],
  [0],
  [19,20,24,30,6,10,12],
  [0],
  [0],
  [17,19,29,30,2,12,14],
  [20,23,24,26,2,12,14],
  [0],
  [0],
  [17,23,26,29,6,10,12],
  [0],
  [17,19,20,23,2,4,6],
  [17,20,26,30,4,10,14],
  [0],
  [0],
  [24,27,29,31,2,4,6],
  [18,22,24,29,4,10,14],
  [0],
  [20,22,24,27,2,12,14],
  [0],
  [0],
  [17,22,27,29,6,10,12],
  [18,20,24,31,6,10,12],
  [0],
  [0],
  [17,18,29,31,2,12,14],
  [0],
  [17,20,27,31,4,10,14],
  [17,18,20,22,2,4,6],
  [0],
  [24],
  [0],
  [0],
  [17,21,24,29,4,8,12],
  [0],
  [17,19,24,27,2,8,10],
  [17,22,24,30,6,8,14],
  [0],
  [0],
  [17,23,24,31,6,8,14],
  [17,18,24,26,2,8,10],
  [0],
  [17,20,24,28,4,8,12],
  [0],
  [0],
  [17]]
def req (b : Fin 256) := demands[b.val]!
def loadAt (b : Fin 256) (x : Fin 32) := ((req b).map (fun a => bitDot a x)).sum
def cap (b : Fin 256) := if (req b).length = 1 then 1 else 4
def enabled (b : Fin 256) : Bool :=
  (req b).all (fun a => a != 0) &&
  ((List.finRange 32).all fun x => x.val%2 != 0 || decide (loadAt b x ≤ cap b)) &&
  decide (5*((List.range 8).map (fun i => loadAt b (oddCol b i))).sum + 33*cap b <
    34*(req b).length)
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem finite_check : ∀ b : Fin 256, countBits 8 b.val % 2 = 0 → enabled b = true := by
  decide +kernel
theorem column_check : ∀ a x : Fin 32, (∑ i : Fin 5,
    (bits a.val : Word 5) i * (bits x.val : Word 5) i).val = bitDot a x := by decide +kernel
theorem bits_nonzero : ∀ a : Fin 32, a ≠ 0 → (bits a.val : Word 5) ≠ 0 := by decide +kernel
def label (w : Word 5) : Fin 32 := ⟨(∑ i, (w i).val * 2^i.val) % 32, Nat.mod_lt _ (by decide)⟩
theorem label_spec : ∀ w : Word 5, (bits (label w).val : Word 5) = w := by decide +kernel
def column5 (g : Word 5 →ₗ[F] Word 73) (j : Fin 73) :=
  label (fun i : Fin 5 => g (Pi.single i 1) j)
theorem read_column (g : Word 5 →ₗ[F] Word 73) (a : Fin 32) (j : Fin 73) :
    (g (bits a.val) j).val = bitDot a (column5 g j) := by
  rw [← column_check]
  simp only [column5,label_spec]
  have expand (x : Word 5) : g x j = ∑ i, x i * g (Pi.single i 1) j := by
    conv_lhs => rw [← BinaryD26.word_eq_sum_single x, map_sum]
    simp [Finset.sum_apply]
  rw [expand]

theorem sum_by {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (z : B → Nat) :
    (∑ a, z (f a)) = ∑ b, (Finset.univ.filter (fun a => f a = b)).card * z b := by
  classical
  calc
    _ = ∑ a, ∑ b, if f a = b then z b else 0 := by simp
    _ = _ := by rw [Finset.sum_comm]; simp [← Finset.sum_filter]

def kind (x : Fin 32) : Fin 9 := if x.val%2=0 then 8 else ⟨x.val%16/2, by omega⟩
def atKind (g : Word 5 →ₗ[F] Word 73) (i : Fin 9) :=
  (Finset.univ.filter fun j => kind (column5 g j) = i).card
def FiveEach (g : Word 5 →ₗ[F] Word 73) := ∀ i : Fin 8, atKind g i.castSucc = 5
def Flat (g : Word 5 →ₗ[F] Word 73) (b : Fin 256) := ∀ j,
  let x := column5 g j
  kind x ≠ 8 → x = oddCol b (kind x).val

theorem sum_slots (g : Word 5 →ₗ[F] Word 73) (h5 : FiveEach g) (z : Fin 9 → Nat) :
    (∑ j, z (kind (column5 g j))) = 5*(∑ i : Fin 8, z i.castSucc) + 33*z 8 := by
  have fibre (t : Fin 9 → Nat) :
      (∑ j, t (kind (column5 g j))) = 5*(∑ i : Fin 8, t i.castSucc) + atKind g 8 * t 8 := by
    rw [sum_by (fun j => kind (column5 g j)) t, Fin.sum_univ_castSucc, Finset.mul_sum]
    change (∑ i : Fin 8, atKind g i.castSucc * t i.castSucc) + _ = _
    apply congrArg (· + atKind g 8 * t 8)
    exact Finset.sum_congr rfl fun i _ => congrArg (· * t i.castSucc) (h5 i)
  have ho := fibre (fun _ => 1)
  simp at ho
  rw [fibre, show atKind g 8 = 33 by omega]

def joint (x : Fin 32) : Nat := bitDot 1 x * bitDot 16 x
def active (b : Fin 256) (i : Fin 9) := if i = 8 then 0 else if b.val.testBit i.val then 1 else 0
theorem even_mask (g : Word 5 →ₗ[F] Word 73) (h5 : FiveEach g) {b : Fin 256} (hf : Flat g b)
    (he : 2 ∣ ∑ j, (g (bits 1) j).val * (g (bits 16) j).val) :
    countBits 8 b.val % 2 = 0 := by
  have lookup : ∀ (t : Fin 256) (x : Fin 32),
      (kind x ≠ 8 → x = oddCol t (kind x).val) → joint x = active t (kind x) := by decide +kernel
  have cnt : ∀ t : Fin 256, (∑ i : Fin 8, active t i.castSucc) = countBits 8 t.val := by decide +kernel
  have hj (j : Fin 73) : (g (bits 1) j).val * (g (bits 16) j).val =
        active b (kind (column5 g j)) := by
    change (g (bits (1 : Fin 32).val) j).val * (g (bits (16 : Fin 32).val) j).val = _
    rw [read_column,read_column]
    exact lookup b (column5 g j) (hf j)
  simp_rw [hj] at he
  rw [sum_slots g h5, cnt] at he
  simp [active] at he
  omega

def budget (b : Fin 256) (i : Fin 9) := if i = 8 then cap b else loadAt b (oddCol b i.val)
theorem excludes_flat (g : Word 5 →ₗ[F] Word 73) (hinj : Function.Injective g)
    (h5 : FiveEach g) {b : Fin 256} (hf : Flat g b)
    (he : 2 ∣ ∑ j, (g (bits 1) j).val * (g (bits 16) j).val)
    (hd : HasMinDistanceAtLeast g.range 34) : False := by
  have valid := finite_check b (even_mask g h5 hf he)
  simp only [enabled, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨hn,hcap⟩,hlt⟩ := valid
  have localBound (j : Fin 73) : loadAt b (column5 g j) ≤ budget b (kind (column5 g j)) := by
    by_cases h : kind (column5 g j) = 8
    · simp [budget,h]
      have hpar : (column5 g j).val % 2 = 0 :=
        (by decide : ∀ x : Fin 32, kind x = 8 → x.val%2=0) _ h
      have t := List.all_eq_true.mp hcap (column5 g j) (List.mem_finRange _)
      simpa [hpar] using t
    · rw [budget, if_neg h]
      exact le_of_eq (congrArg (loadAt b) (hf j h))
  have lower (a : Fin 32) (ha : a ∈ req b) : 34 ≤ ∑ j, bitDot a (column5 g j) := by
    have ne : a ≠ 0 := by simpa using List.all_eq_true.mp hn a ha
    have ha0 : g (bits a.val) ≠ 0 := fun eq => bits_nonzero a ne (hinj (eq.trans g.map_zero.symm))
    have d := hd _ ⟨_,rfl⟩ ha0
    change 34 ≤ hammingNorm (g (bits a.val)) at d
    simpa only [norm_eq_sum, read_column] using d
  have aggregate (as : List (Fin 32)) (hh : ∀ a ∈ as, 34 ≤ ∑ j, bitDot a (column5 g j)) :
      34*as.length ≤ ∑ j, (as.map (fun a => bitDot a (column5 g j))).sum := by
    induction as with
    | nil => simp
    | cons a t ih =>
      have h1 := hh a (by simp)
      have h2 := ih (fun z hz => hh z (by simp [hz]))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Finset.sum_add_distrib, Nat.mul_succ]
      omega
  have l := aggregate (req b) lower
  change 34*(req b).length ≤ ∑ j, loadAt b (column5 g j) at l
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => localBound j)
  rw [sum_slots g h5] at u
  have occ : ∀ t : Fin 256, (∑ i : Fin 8, budget t i.castSucc) =
      ((List.range 8).map (fun i => loadAt t (oddCol t i))).sum := by decide +kernel
  rw [occ] at u
  rw [show budget b 8 = cap b by simp [budget]] at u
  omega
#print axioms Binary73.EightT.excludes_flat
end Binary73.EightT

import Binary73.TypeBC.Refine












namespace Binary73.TypeBC.Rows
open Model Refine


def Wt (K : Case) (z : Nat) (g : Nat → Nat) (u : Nat) : Nat :=
  outer K.e z + ((List.range 15).map (fun i => contrib K i u (g i))).sum


def U0 (j : Nat) : List Nat := (List.range 16).filter (fun u => dotp (j+1) u == 0)
def U1 (j : Nat) : List Nat := (List.range 16).filter (fun u => !(dotp (j+1) u == 0))


theorem sum_swap (f : Nat → Nat → Nat) (n : Nat) : ∀ L : List Nat,
    (L.map (fun u => ((List.range n).map (fun i => f i u)).sum)).sum =
      ((List.range n).map (fun i => (L.map (fun u => f i u)).sum)).sum
  | [] => by simp
  | u :: L => by
    rw [List.map_cons, List.sum_cons, sum_swap f n L]
    rw [← List.sum_map_add]
    simp

theorem sum_const_add (c : Nat) (h : Nat → Nat) : ∀ L : List Nat,
    (L.map (fun u => c + h u)).sum = L.length * c + (L.map h).sum
  | [] => by simp
  | u :: L => by
    rw [List.map_cons, List.sum_cons, sum_const_add c h L, List.length_cons, List.map_cons, List.sum_cons]
    rw [Nat.add_mul]; omega


theorem sum_Wt (K : Case) (z : Nat) (g : Nat → Nat) (U : List Nat) :
    (U.map (Wt K z g)).sum = U.length * outer K.e z +
      ((List.range 15).map (fun i => zeroCount i U * g i + oneCount i U * (K.m (i+1) - g i))).sum := by
  unfold Wt
  rw [sum_const_add, sum_swap (fun i u => contrib K i u (g i)) 15 U]
  congr 2
  apply List.map_congr_left
  intro i _
  exact (sum_contrib_split K i (g i) U).1


theorem counts : ∀ i < 15, ∀ j < 15,
    zeroCount i (U0 j) = (if i = j then 8 else 4) ∧ oneCount i (U0 j) = (if i = j then 0 else 4) ∧
    zeroCount i (U1 j) = (if i = j then 0 else 4) ∧ oneCount i (U1 j) = (if i = j then 8 else 4) := by
  decide

theorem counts_all : ∀ i < 15, zeroCount i (List.range 16) = 8 ∧ oneCount i (List.range 16) = 8 := by
  decide

theorem len_U : ∀ j < 15, (U0 j).length = 8 ∧ (U1 j).length = 8 := by decide


theorem sum_eq_of (a b c d : Nat → Nat) : ∀ L : List Nat, (∀ i ∈ L, a i + c i = b i + d i) →
    (L.map a).sum + (L.map c).sum = (L.map b).sum + (L.map d).sum
  | [], _ => by simp
  | i :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h i (List.mem_cons_self ..)
    have h2 := sum_eq_of a b c d L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega


theorem sum_ind (j : Nat) (v : Nat) : ∀ n, j < n →
    ((List.range n).map (fun i => if i = j then v else 0)).sum = v
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n+1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hj : j < n
    · rw [sum_ind j v n hj]; simp; omega
    · have : j = n := by omega
      subst this
      have : ((List.range j).map (fun i => if i = j then v else 0)).sum = 0 := by
        rw [List.sum_eq_zero]
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        simp [show i ≠ j by omega]
      rw [this]; simp


theorem walsh_row (K : Case) (z : Nat) (g : Nat → Nat) (hg : ∀ i < 15, g i ≤ K.m (i+1))
    (j : Nat) (hj : j < 15) :
    (U0 j |>.map (Wt K z g)).sum + 8 * K.m (j+1) = (U1 j |>.map (Wt K z g)).sum + 16 * g j := by
  rw [sum_Wt, sum_Wt, (len_U j hj).1, (len_U j hj).2]
  have key := sum_eq_of
    (fun i => zeroCount i (U0 j) * g i + oneCount i (U0 j) * (K.m (i+1) - g i))
    (fun i => zeroCount i (U1 j) * g i + oneCount i (U1 j) * (K.m (i+1) - g i))
    (fun i => if i = j then 8 * K.m (j+1) else 0)
    (fun i => if i = j then 16 * g j else 0) (List.range 15) (by
      intro i hi
      have hi' := List.mem_range.mp hi
      obtain ⟨a, b, c, d⟩ := counts i hi' j hj
      have hgi := hg i hi'
      rw [a, b, c, d]
      by_cases e : i = j
      · subst e; simp <;> omega
      · simp only [e, if_false] <;> omega)
  rw [sum_ind j _ 15 hj, sum_ind j _ 15 hj] at key
  omega


theorem walsh_total (K : Case) (z : Nat) (g : Nat → Nat) (hg : ∀ i < 15, g i ≤ K.m (i+1)) :
    ((List.range 16).map (Wt K z g)).sum =
      16 * outer K.e z + ((List.range 15).map (fun i => 8 * K.m (i+1))).sum := by
  rw [sum_Wt, List.length_range]
  congr 1
  apply congrArg
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  obtain ⟨a, b⟩ := counts_all i hi'
  rw [a, b]
  have := hg i hi'
  omega

end Binary73.TypeBC.Rows

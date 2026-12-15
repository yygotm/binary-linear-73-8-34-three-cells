import Binary73.FZero49
namespace Binary73.FZero
open BinaryBasics Binary58 CodeArithmetic
open scoped BigOperators

def copies (us : List (Fin 8)) (m : Fin 8 → Nat) :=
  us.flatMap (fun x => List.replicate (m x) x)
theorem copies_count (us : List (Fin 8)) (m : Fin 8 → Nat) (i : Fin 8) :
    (copies us m).count i = us.count i * m i := by
  induction us with
  | nil => simp [copies]
  | cons u us ih =>
    change (List.replicate (m u) u ++ copies us m).count i = _
    by_cases h : u=i
    · subst u
      simp [List.count_append, ih, Nat.add_mul, Nat.add_comm]
    · simp [List.count_append,ih,List.count_replicate,h]
theorem copies_length (us : List (Fin 8)) (m : Fin 8 → Nat) :
    (copies us m).length = (us.map m).sum := by
  induction us with
  | nil => simp [copies]
  | cons u us ih => simpa [copies] using congrArg (m u + ·) ih

def strings : Nat → List (List (Fin 8))
  | 0 => [[]]
  | n+1 => (List.finRange 8).flatMap fun u => (strings n).map (u :: ·)
theorem string_mem (xs : List (Fin 8)) : xs ∈ strings xs.length := by
  induction xs with
  | nil => simp [strings]
  | cons u xs ih => exact List.mem_flatMap.mpr ⟨u,List.mem_finRange _,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

def inputWeight (b : Fin 256) (xs : List (Fin 8)) (u : Fin 16) : Nat :=
  let i : Fin 8 := ⟨u.val/2,by omega⟩
  let d := base b i
  (if u.val%2=0 then d.toNat else (-d).toNat) + xs.count i

def totalBase (b : Fin 256) := ∑ i, ((base b i).toNat + (-base b i).toNat)
def options (b : Fin 256) :=
  if (List.finRange 8).all (fun x => numerator b x % 8 == 0) then
    ([0,1,2,3] : List Nat).flatMap fun n => if totalBase b + 2*n = 8 then strings n else []
  else []

theorem has_input {k : Fin 16 → Nat} (hk : limitRow k) :
    ∃ (b : Fin 256) (xs : List (Fin 8)), xs ∈ options b ∧ ∀ u, k u = inputWeight b xs u := by
  obtain ⟨b,hi,hc,small⟩ := recover hk
  let xs := copies (List.finRange 8) (extra k)
  have nx (i : Fin 8) : xs.count i = extra k i := by
    have ho : ∀ i : Fin 8, (List.finRange 8).count i=1 := by decide
    simp [xs,copies_count,ho]
  have len : xs.length = ∑ i, extra k i := by
    rw [show xs = copies (List.finRange 8) (extra k) from rfl,copies_length]
    rw [← List.ofFn_eq_map,List.sum_ofFn]
  have pairs : (∑ x : Fin 8, (k (evenIndex x) + k (oddIndex x))) = ∑ i, k i := by
    simp only [Fin.sum_univ_succ,evenIndex,oddIndex]
    change (k 0 + k 1) + ((k 2 + k 3) + ((k 4 + k 5) + ((k 6 + k 7) + ((k 8 + k 9) + ((k 10 + k 11) + ((k 12 + k 13) + ((k 14 + k 15) + (0)))))))) = k 0 + (k 1 + (k 2 + (k 3 + (k 4 + (k 5 + (k 6 + (k 7 + (k 8 + (k 9 + (k 10 + (k 11 + (k 12 + (k 13 + (k 14 + (k 15 + (0))))))))))))))))
    omega
  have mass : totalBase b + 2*xs.length = 8 := by
    apply Eq.trans _ (pairs.trans hk.1)
    rw [totalBase,len,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hh := hc x
    omega
  refine ⟨b,xs,?_,?_⟩
  · have ok : (List.finRange 8).all (fun x => numerator b x % 8 == 0) = true := by
      apply List.all_eq_true.mpr
      exact fun x _ => beq_iff_eq.mpr (hi x)
    simp only [options,ok,ite_true]
    apply List.mem_flatMap.mpr
    have bound : xs.length ≤ 3 := len ▸ small
    have lenmem : xs.length ∈ ([0,1,2,3] : List Nat) := by
      interval_cases h : xs.length <;> simp_all
    exact ⟨xs.length,lenmem,by simpa [mass] using string_mem xs⟩
  · intro u
    let i : Fin 8 := ⟨u.val/2,by omega⟩
    by_cases he : u.val%2=0
    · have hu : evenIndex i = u := Fin.ext (by change 2*(u.val/2)=u.val; omega)
      change k u = (if u.val%2=0 then (base b i).toNat else (-(base b i)).toNat) + xs.count i
      rw [if_pos he,nx]
      exact hu ▸ (hc i).1
    · have hu : oddIndex i = u := Fin.ext (by change 2*(u.val/2)+1=u.val; omega)
      change k u = (if u.val%2=0 then (base b i).toNat else (-(base b i)).toNat) + xs.count i
      rw [if_neg he,nx]
      exact hu ▸ (hc i).2

def image (m : Nat) (u : Fin 16) : Fin 16 := ⟨(m >>> (4*u.val))%16,by omega⟩
/-- An affine bijection with translation in K, fixing the direction v, preserving K. -/
def Allowed (m : Nat) : Prop :=
  Function.Bijective (image m) ∧ (image m 0).val < 4 ∧
  ((image m 1) ^^^ (image m 0)) = 1 ∧
  (∀ u : Fin 16, u.val < 4 ↔ (image m u).val < 4) ∧
  ∀ u v : Fin 16, image m (u ^^^ v) = image m u ^^^ image m v ^^^ image m 0
def permBit (m : Nat) : Bool :=
  (List.finRange 16).all (fun u => (List.finRange 16).all (fun v =>
    decide (image m u = image m v → u=v))) &&
  decide ((image m 0).val < 4 ∧ (image m 1 ^^^ image m 0) = 1 ∧
    (∀ u : Fin 16, u.val < 4 ↔ (image m u).val < 4) ∧
    ∀ u v : Fin 16, image m (u ^^^ v) = image m u ^^^ image m v ^^^ image m 0)
theorem permitted_move {m} (h : permBit m = true) : Allowed m := by
  simp only [permBit,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨Finite.injective_iff_bijective.mp ?_,h.2⟩
  intro a b
  have z := List.all_eq_true.mp (List.all_eq_true.mp h.1 a (List.mem_finRange _)) b (List.mem_finRange _)
  exact of_decide_eq_true z

def digit (r : Nat) (u : Fin 16) := (r >>> (4*u.val))%16
def fitsMove (reps moves : Array Nat) (b : Fin 256) (xs : List (Fin 8)) (t : Nat) : Bool :=
  let r := t/1024
  let m := t%1024
  decide (r < reps.size ∧ m < moves.size) &&
    (List.finRange 16).all fun u => inputWeight b xs u == digit reps[r]! (image moves[m]! u)

def aligned (rs ms : Array Nat) (b : Fin 256) : List (List (Fin 8)) → List Nat → Bool
  | [],[] => true
  | x::xs,t::ts => fitsMove rs ms b x t && aligned rs ms b xs ts
  | _,_ => false
theorem member_move {rs ms b xs ts} (ha : aligned rs ms b xs ts = true)
    {x : List (Fin 8)} (hx : x ∈ xs) : ∃ t, fitsMove rs ms b x t = true := by
  induction xs generalizing ts with
  | nil => simp at hx
  | cons y ys ih =>
    cases ts with
    | nil => simp [aligned] at ha
    | cons t ts =>
      simp only [aligned,Bool.and_eq_true] at ha
      rcases List.mem_cons.mp hx with eq|hm
      · exact ⟨t,eq ▸ ha.1⟩
      · exact ih ha.2 hm
#print axioms Binary73.FZero.has_input
end Binary73.FZero

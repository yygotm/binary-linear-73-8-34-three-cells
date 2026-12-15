import Mathlib.Tactic
import BinaryD26.Basic
import Binary73.Types










namespace Binary73.Heavy71C

open BinaryBasics CodeArithmetic Binary58
open scoped BigOperators


def cnt1 {k : ℕ} (T : Finset (Word k)) (a : Word k) : ℕ :=
  (T.filter (fun x => dot a x = 1)).card


def cntv {k : ℕ} (S : Finset (Word k)) (y : Word k) (v : F) : ℕ :=
  (S.filter (fun s => dot y s + v = 1)).card


def Good {k : ℕ} (T : Finset (Word k)) (n d : ℕ) : Prop :=
  (0 : Word k) ∉ T ∧ T.card = n ∧ ∀ a : Word k, a ≠ 0 → d ≤ cnt1 T a

theorem F_cases (c : F) : c = 0 ∨ c = 1 := by revert c; decide

theorem F_ne_zero_iff (c : F) : c ≠ 0 ↔ c = 1 := by revert c; decide

theorem cntv_zero {k : ℕ} (S : Finset (Word k)) (y : Word k) : cntv S y 0 = cnt1 S y := by
  simp [cntv, cnt1]

theorem cntv_one {k : ℕ} (S : Finset (Word k)) (y : Word k) :
    cntv S y 1 + cnt1 S y = S.card := by
  unfold cntv cnt1
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro s _
  rcases F_cases (dot y s) with h | h <;> rw [h] <;> decide


def dotL {k : ℕ} (a : Word k) : Word k →ₗ[F] F where
  toFun x := dot a x
  map_add' x y := dot_add_right a x y
  map_smul' c x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem dot_single {k : ℕ} (a : Word k) (i : Fin k) : dot a (Pi.single i 1) = a i := by
  classical
  simp [dot, Pi.single_apply]

theorem lin_eq_dot {k : ℕ} (l : Word k →ₗ[F] F) (x : Word k) :
    l x = dot (fun i => l (Pi.single i 1)) x := by
  classical
  have hx : (∑ i, x i • (Pi.single i (1 : F) : Word k)) = x := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem eq_zero_of_dot {k : ℕ} (a : Word k) (h : ∀ x, dot a x = 0) : a = 0 := by
  funext i
  have := h (Pi.single i 1)
  rwa [dot_single] at this


def adj {k : ℕ} (g : Word k →ₗ[F] Word k) (a : Word k) : Word k :=
  fun i => dot a (g (Pi.single i 1))

theorem dot_adj {k : ℕ} (g : Word k →ₗ[F] Word k) (a x : Word k) :
    dot a (g x) = dot (adj g a) x :=
  lin_eq_dot ((dotL a).comp g) x

theorem adj_ne_zero {k : ℕ} (g : Word k ≃ₗ[F] Word k) {a : Word k} (ha : a ≠ 0) :
    adj g.toLinearMap a ≠ 0 := by
  intro h
  apply ha
  apply eq_zero_of_dot
  intro w
  have := dot_adj g.toLinearMap a (g.symm w)
  rw [h] at this
  simpa [dot] using this

theorem cnt1_image {k : ℕ} (T : Finset (Word k)) (g : Word k ≃ₗ[F] Word k) (a : Word k) :
    cnt1 (T.image g) a = cnt1 T (adj g.toLinearMap a) := by
  unfold cnt1
  rw [Finset.filter_image, Finset.card_image_of_injective _ g.injective]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  rw [← dot_adj]
  rfl

theorem good_image {k n d : ℕ} {T : Finset (Word k)} (h : Good T n d)
    (g : Word k ≃ₗ[F] Word k) : Good (T.image g) n d := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp h0
    have : x = 0 := g.injective (hgx.trans g.map_zero.symm)
    exact h.1 (this ▸ hx)
  · rw [Finset.card_image_of_injective _ g.injective]; exact h.2.1
  · intro a ha
    rw [cnt1_image]
    exact h.2.2 _ (adj_ne_zero g ha)


noncomputable def encT {k n : ℕ} (T : Finset (Word k)) (e : T ≃ Fin n) : Word k →ₗ[F] Word n where
  toFun y := fun j => dot y (e.symm j).val
  map_add' x y := by funext j; exact dot_add_left x y _
  map_smul' c x := by
    funext j
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem wt_encT {k n : ℕ} (T : Finset (Word k)) (e : T ≃ Fin n) (y : Word k) :
    wt (encT T e y) = cnt1 T y := by
  unfold cnt1
  rw [show wt (encT T e y) = (Finset.univ.filter (fun j => encT T e y j ≠ 0)).card from rfl]
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Finset.sum_coe_sort T (fun x => if dot y x = 1 then 1 else 0)]
  rw [← Equiv.sum_comp e.symm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [F_ne_zero_iff]
  rfl


theorem exists_cnt_eq {k n d : ℕ} {T : Finset (Word k)} (hT : Good T n d) (hd : 0 < d)
    (hg : n < g k (d + 1)) : ∃ a : Word k, a ≠ 0 ∧ cnt1 T a = d := by
  let e : T ≃ Fin n := T.equivFinOfCardEq hT.2.1
  let f := encT T e
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    by_contra hne
    have h1 := hT.2.2 y hne
    rw [← wt_encT T e y] at h1
    have h0 : wt (encT T e y) = 0 := by
      change wt (f y) = 0
      rw [hy]; exact hammingNorm_zero
    omega
  have hr : rank f.range = k := by
    change Module.finrank F f.range = k
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  have hdist : HasMinDistanceAtLeast f.range d := by
    rintro _ ⟨y, rfl⟩ hne
    have hy : y ≠ 0 := by
      rintro rfl; exact hne f.map_zero
    have := hT.2.2 y hy
    rwa [← wt_encT T e y] at this
  obtain ⟨⟨_, y, rfl⟩, hx⟩ := BinaryD26.exists_weight_eq hr hdist hg
  refine ⟨y, ?_, ?_⟩
  · rintro rfl
    have h0 : wt (f 0) = 0 := by rw [f.map_zero]; exact hammingNorm_zero
    change wt (f 0) = d at hx
    omega
  · rw [← wt_encT T e y]; exact hx


theorem exists_coord {k : ℕ} (a : Word (k + 1)) (ha : a ≠ 0) :
    ∃ gg : Word (k + 1) ≃ₗ[F] Word (k + 1), ∀ x, gg x 0 = dot a x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  let u : Word (k + 1) := Pi.single i 1
  let l : Word (k + 1) →ₗ[F] F := dotL a
  have lu : l u = 1 := by
    change dot a (Pi.single i 1) = 1
    rw [dot_single]; exact (F_ne_zero_iff _).mp hi
  have ln : l ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h u
    rw [lu] at this
    exact one_ne_zero this
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero ln
  have rk : Module.finrank F l.ker = k := by
    rw [Module.finrank_fin_fun] at h; omega
  letI : Module.Free F l.ker := Module.Free.of_divisionRing F l.ker
  let b : Word k ≃ₗ[F] l.ker := (Module.finBasisOfFinrankEq F l.ker rk).equivFun.symm
  let f : Word (k + 1) →ₗ[F] Word (k + 1) := {
    toFun := fun x => x 0 • u + (b (Fin.tail x)).val
    map_add' := fun x y => by
      change (x 0 + y 0) • u + (b (Fin.tail x + Fin.tail y)).val = _
      rw [add_smul, map_add]; change _ + (_ + _) = (_ + _) + (_ + _); abel
    map_smul' := fun c x => by
      change (c * x 0) • u + (b (c • Fin.tail x)).val = _
      rw [map_smul, smul_add, smul_smul]; rfl }
  have lf : ∀ z, l (f z) = z 0 := by
    intro z
    change l (z 0 • u + (b (Fin.tail z)).val) = z 0
    rw [map_add, map_smul, lu, show l (b (Fin.tail z)).val = 0 from (b _).property]
    simp
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have ev := lf x
    rw [hx, map_zero] at ev
    change x 0 • u + (b (Fin.tail x)).val = 0 at hx
    rw [← ev, zero_smul, zero_add] at hx
    have t := b.injective ((Subtype.ext hx).trans b.map_zero.symm)
    rw [← Fin.cons_self_tail x, ← ev, t]
    ext j; exact Fin.cases rfl (fun _ => rfl) j
  have surj : Function.Surjective f := LinearMap.injective_iff_surjective.mp inj
  let fe : Word (k + 1) ≃ₗ[F] Word (k + 1) := LinearEquiv.ofBijective f ⟨inj, surj⟩
  refine ⟨fe.symm, ?_⟩
  intro x
  have := lf (fe.symm x)
  rw [show f (fe.symm x) = x from fe.apply_symm_apply x] at this
  exact this.symm


def liftTail {k : ℕ} (gg : Word k ≃ₗ[F] Word k) : Word (k + 1) ≃ₗ[F] Word (k + 1) where
  toFun x := (Fin.cons (x 0) (gg (Fin.tail x)) : Word (k + 1))
  invFun x := (Fin.cons (x 0) (gg.symm (Fin.tail x)) : Word (k + 1))
  map_add' x y := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change gg (Fin.tail x + Fin.tail y) i = gg (Fin.tail x) i + gg (Fin.tail y) i
      rw [map_add]; rfl
  map_smul' c x := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change gg (c • Fin.tail x) i = c • gg (Fin.tail x) i
      rw [map_smul]; rfl
  left_inv x := by
    change (Fin.cons (x 0) (gg.symm (gg (Fin.tail x))) : Word (k + 1)) = x
    rw [gg.symm_apply_apply]; exact Fin.cons_self_tail x
  right_inv x := by
    change (Fin.cons (x 0) (gg (gg.symm (Fin.tail x))) : Word (k + 1)) = x
    rw [gg.apply_symm_apply]; exact Fin.cons_self_tail x

theorem liftTail_zero {k : ℕ} (gg : Word k ≃ₗ[F] Word k) (x : Word (k + 1)) :
    liftTail gg x 0 = x 0 := rfl

theorem liftTail_tail {k : ℕ} (gg : Word k ≃ₗ[F] Word k) (x : Word (k + 1)) :
    Fin.tail (liftTail gg x) = gg (Fin.tail x) := rfl


def sl {k : ℕ} (T : Finset (Word (k + 1))) (c : F) : Finset (Word k) :=
  (T.filter (fun t => t 0 = c)).image Fin.tail

theorem card_sl_filter {k : ℕ} (T : Finset (Word (k + 1))) (c : F) (Q : Word k → Prop)
    [DecidablePred Q] :
    ((sl T c).filter Q).card = (T.filter (fun t => t 0 = c ∧ Q (Fin.tail t))).card := by
  unfold sl
  rw [Finset.filter_image, Finset.card_image_of_injOn, Finset.filter_filter]
  intro s hs t ht h
  simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hs ht
  rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail t, h, hs.1.2, ht.1.2]

theorem card_sl {k : ℕ} (T : Finset (Word (k + 1))) (c : F) :
    (sl T c).card = (T.filter (fun t => t 0 = c)).card := by
  have := card_sl_filter T c (fun _ => True)
  simpa using this

theorem dot_cons {k : ℕ} (α : F) (y : Word k) (t : Word (k + 1)) :
    dot (Fin.cons α y : Word (k + 1)) t = α * t 0 + dot y (Fin.tail t) := by
  simp [dot, Fin.sum_univ_succ, Fin.tail]


theorem cntv_split {k : ℕ} (T : Finset (Word (k + 1))) (α : F) (y : Word k) (v : F) :
    cntv T (Fin.cons α y : Word (k + 1)) v = cntv (sl T 0) y v + cntv (sl T 1) y (v + α) := by
  unfold cntv
  rw [card_sl_filter, card_sl_filter, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [dot_cons]
  rcases F_cases (t 0) with h | h
  · simp [h]
  · have e : α + dot y (Fin.tail t) + v = dot y (Fin.tail t) + (v + α) := by ring
    simp [h, e]

theorem zero_notin_sl_zero {k : ℕ} {T : Finset (Word (k + 1))} (h0 : (0 : Word (k + 1)) ∉ T) :
    (0 : Word k) ∉ sl T 0 := by
  intro h
  obtain ⟨t, ht, htt⟩ := Finset.mem_image.mp h
  have ht' := Finset.mem_filter.mp ht
  apply h0
  have : t = 0 := by
    rw [← Fin.cons_self_tail t, ht'.2, htt]
    ext j; exact Fin.cases rfl (fun _ => rfl) j
  exact this ▸ ht'.1

end Binary73.Heavy71C

#print axioms Binary73.Heavy71C.exists_cnt_eq
#print axioms Binary73.Heavy71C.exists_coord
#print axioms Binary73.Heavy71C.cntv_split
#print axioms Binary73.Heavy71C.good_image

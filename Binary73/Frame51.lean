import Binary73.Quintets51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

private theorem twozero (a : Q) : a+a=0 := by ext i; exact (by decide : ∀ t : F,t+t=0) _

def standard : Finset (Word 4) := {smallWord 1,smallWord 2,smallWord 4,smallWord 8,smallWord 15}
theorem standard_facts : standard.card=5 ∧ (∑ v ∈ standard,v)=0 := by decide +kernel

def diff (s : Sites) (Q : Submodule F C) : Q →ₗ[F] Word 4 where
  toFun z := fun i => values s z i.succ + values s z 0
  map_add' z w := by funext i; change (z.val.val (s i.succ)+w.val.val (s i.succ))+(z.val.val (s 0)+w.val.val (s 0))=(z.val.val (s i.succ)+z.val.val (s 0))+(w.val.val (s i.succ)+w.val.val (s 0)); abel
  map_smul' c z := by funext i; change c*z.val.val (s i.succ)+c*z.val.val (s 0)=c*(z.val.val (s i.succ)+z.val.val (s 0)); ring

theorem diff_zero (s : Sites) (z : Q) : diff s Q z=0 ↔ normal s z :=
  (by decide +kernel : ∀ x : Word 5, (fun i : Fin 4 => x i.succ+x 0) = 0 ↔ ∀ j,x j=x 0) _
theorem diff_minor (s : Sites) (z : Q) : diff s Q z ∈ standard ↔ minority s z :=
  (by decide +kernel : ∀ x : Word 5, (fun i : Fin 4 => x i.succ+x 0) ∈ standard ↔ ones x=1 ∨ ones x=4) _

/-- Two size-five zero-sum sets in one six-point set must coincide. -/
theorem same_frame (Z M : Finset Q) (e : Q) (cz : Z.card=5) (cm : M.card=5)
    (sz : (∑ z ∈ Z,z)=0) (sm : (∑ z ∈ M,z)=0) (incl : M ⊆ insert e Z) : M=Z := by
  by_cases he : e∈Z
  · rw [Finset.insert_eq_of_mem he] at incl
    exact Finset.eq_of_subset_of_card_le incl (by omega)
  let S := insert e Z
  have size : S.card=6 := by simp [S,he,cz]
  have rem : (S \ M).card=1 := by rw [Finset.card_sdiff_of_subset incl,size,cm]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp rem
  have aeq : a=e := by
    have h := Finset.sum_sdiff incl (f:=fun t => t)
    rw [ha,Finset.sum_singleton,sm,add_zero] at h
    simpa [S,he,sz] using h
  have em : e ∉ M := by
    intro em
    have m : e ∈ S \ M := by rw [ha,aeq]; simp
    exact (Finset.mem_sdiff.mp m).2 em
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro x hx
  exact (Finset.mem_insert.mp (incl hx)).resolve_left fun eq => em (eq ▸ hx)

/-- No four distinct members of Z can sum to zero, since the fifth would be zero. -/
theorem pair_unique (Z : Finset Q) (e a b : Q) (size : Z.card=5) (zero : 0∉Z)
    (sum : (∑ z ∈ Z,z)=0) (en : e≠0)
    (ha : a∈Z) (hae : a+e∈Z) (hb : b∈Z) (hbe : b+e∈Z) : b=a ∨ b=a+e := by
  by_contra! bad
  have cancel (x : Q) : x+e≠x := by intro h; apply en; exact add_left_cancel (h.trans (add_zero x).symm)
  have ae_b : a+e≠b := Ne.symm bad.2
  have be_a : b+e≠a := by
    intro h; apply bad.2
    rw [←h,add_assoc,twozero,add_zero]
  have diff2 : a+e≠b+e := fun h => bad.1 (add_right_cancel h).symm
  let S : Finset Q := {a,a+e,b,b+e}
  have incl : S ⊆ Z := by
    intro z hz; simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have cs : S.card=4 := by simp [S,Ne.symm (cancel a),Ne.symm (cancel b),Ne.symm bad.1,Ne.symm be_a,ae_b,diff2]
  have ss : (∑ z∈S,z)=0 := by
    simp [S,Ne.symm (cancel a),Ne.symm (cancel b),Ne.symm bad.1,Ne.symm be_a,ae_b,diff2]
    calc
      _ = (a+a)+(b+b)+(e+e) := by abel
      _ = 0 := by simp only [twozero,zero_add]
  have rem : (Z \ S).card=1 := by rw [Finset.card_sdiff_of_subset incl,size,cs]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp rem
  have both := Finset.sum_sdiff incl (f:=fun s => s)
  rw [ht,Finset.sum_singleton,ss,add_zero,sum] at both
  have mem : t∈Z \ S := by rw [ht]; simp
  exact zero (both ▸ (Finset.mem_sdiff.mp mem).1)

/-- A linear image of dimension at least three in F₂⁴ meets the five-point
    frame. Otherwise every frame point maps to 1 in a one-dimensional quotient. -/
theorem meets_standard {V : Type*} [AddCommGroup V] [Module F V] (L : V →ₗ[F] Word 4) (d : 3 ≤ Module.finrank F L.range) :
    ∃ z : V, L z ∈ standard := by
  by_cases full : L.range=⊤
  · obtain ⟨x,h⟩ := (LinearMap.range_eq_top.mp full) (smallWord 1)
    exact ⟨x,by rw [h]; simp [standard]⟩
  obtain ⟨f,fn,fvan⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr full) inferInstance
  have incl : L.range ≤ f.ker := by
    intro u hu
    have m : f u ∈ L.range.map f := ⟨u,hu,rfl⟩
    rw [fvan] at m; exact m
  have fk : f.ker < ⊤ := lt_top_iff_ne_top.mpr (fun h => fn (LinearMap.ker_eq_top.mp h))
  have kdim := Submodule.finrank_lt_finrank_of_lt fk
  have topdim : Module.finrank F (⊤ : Submodule F (Word 4))=4 := by simp [Word,F]
  have same : L.range=f.ker := by
    by_contra ne; have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne incl ne); omega
  by_contra! no
  have all (x : Word 4) (hx : x∈standard) : f x=1 := by
    apply (by decide : ∀ t : F,t≠0 → t=1) _
    intro h
    have mem : x∈L.range := same.symm ▸ (show x∈f.ker from h)
    obtain ⟨v,rfl⟩ := mem; exact no v hx
  have total := congrArg f standard_facts.2
  rw [map_sum,map_zero,Finset.sum_congr rfl all,Finset.sum_const,standard_facts.1] at total
  exact (by decide : (5:Nat) • (1:F) ≠ 0) total

/-- Local geometric alternatives at s=0. The statement is on five actual sites. -/
theorem frame_or_pair (s : Sites) (e : Q) (Z : Finset Q) (dim : Module.finrank F Q=4)
    (card : Z.card=5) (sum : (∑ z∈Z,z)=0)
    (norm : ∀ z : Q, normal s z → z=0 ∨ z=e)
    (minor : ∀ z : Q, minority s z → z=e ∨ z∈Z) :
    (∀ z∈Z, minority s z) ∨ ∃ z : Q, z∈Z ∧ z+e∈Z ∧ minority s z ∧ minority s (z+e) := by
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup Q := Submodule.addCommGroup (R:=F) (M:=C) Q
  let L := diff s Q
  by_cases inj : Function.Injective L
  · let g := LinearEquiv.ofBijective L ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa [Word,F] using dim : Module.finrank F Q=Module.finrank F (Word 4))).mp inj⟩
    let M := standard.map g.symm.toEquiv.toEmbedding
    have mem (z : Q) : z ∈ M ↔ minority s z := by
      rw [←diff_minor]; change _ ↔ g z ∈ standard
      simp [M]
    have cm : M.card=5 := (Finset.card_map _).trans standard_facts.1
    have sm : (∑ z∈M,z)=0 := by
      change (∑ z∈standard.map _,z)=0
      rw [Finset.sum_map]; change (∑ z∈standard,g.symm z)=0
      rw [←map_sum,standard_facts.2,map_zero]
    have eq := same_frame Z M e card cm sum (sm) (fun z h => Finset.mem_insert.mpr (minor z ((mem z).mp h)))
    exact Or.inl fun z hz => (mem z).mp (eq ▸ hz)
  · have existsKer : ∃ z : Q, z∈L.ker ∧ z≠0 := by
      by_contra! h; apply inj
      rw [←LinearMap.ker_eq_bot]; exact bot_unique (fun w hw => (show w=0 from h w hw))
    obtain ⟨z,hz,ne⟩ := existsKer
    have ze := (norm z ((diff_zero s z).mp hz)).resolve_left ne
    have he : L e=0 := ze ▸ hz
    have inc : L.ker ≤ Submodule.span F {e} := by
      intro w hw
      rcases norm w ((diff_zero s w).mp hw) with h|h
      · rw [h]; exact Submodule.zero_mem _
      · rw [h]; exact Submodule.mem_span_singleton_self _
    have kd := (Submodule.finrank_mono inc).trans (show Module.finrank F (Submodule.span F {e}) ≤ 1 by simpa using (finrank_span_le_card (R:=F) ({e} : Set Q)))
    have dr := LinearMap.finrank_range_add_finrank_ker L
    obtain ⟨x,hx⟩ := meets_standard L (by omega)
    have not0 : (0:Word 4) ∉ standard := by decide
    have xne : x ≠ e := fun h => not0 ((h ▸ he : L x=0) ▸ hx)
    have xe : L (x+e)=L x := by rw [map_add,he,add_zero]
    have hxe := (diff_minor s (x+e)).mp (xe.symm ▸ hx)
    have nx : x+e≠e := fun h => not0 (he ▸ (h ▸ (xe.symm ▸ hx)))
    have mx := (diff_minor s x).mp hx
    exact Or.inr ⟨x,(minor x mx).resolve_left xne,(minor (x+e) hxe).resolve_left nx,mx,hxe⟩
end
end Binary73.Trunk51

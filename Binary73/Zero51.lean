import Binary73.ZeroFrame51
import Binary73.HeavyRow51
import Binary73.Trunk51
namespace Binary73.Trunk51
open BinaryBasics Binary58 CodeArithmetic Leaf50
open scoped BigOperators Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C}

private theorem self0 (x : Q) : x+x=0 := by ext i; exact (by decide : ∀ t : F,t+t=0) _

theorem common_two (Z : Finset Q) (e : Q) (en : e≠0) (s : Fin 8 → Sites)
    (card : Z.card=5) (zero : 0∉Z) (sum : (∑ z∈Z,z)=0) (dim : Module.finrank F Q=4)
    (norm : ∀ i (z : Q), normal (s i) z → z=0 ∨ z=e)
    (minor : ∀ i (z : Q), minority (s i) z → z=e ∨ z∈Z) :
    ∃ a b : Q, a ∈ Z ∧ b ∈ Z ∧ a≠e ∧ b≠e ∧ a≠b ∧
      ∀ i, minority (s i) a ∧ minority (s i) b := by
  have geom (i) := frame_or_pair (s i) e Z dim card sum (norm i) (minor i)
  by_cases has : ∃ a : Q, a ∈ Z ∧ a+e∈Z
  · obtain ⟨a,ha,hb⟩ := has
    have an : a≠0 := fun eq => zero (eq ▸ ha)
    have ae : a≠e := fun eq => zero (self0 e ▸ (eq ▸ hb : e+e∈Z))
    have be : a+e≠e := fun eq => an (add_right_cancel (eq.trans (zero_add e).symm))
    have ne : a≠a+e := fun eq => en (add_left_cancel (eq.symm.trans (add_zero a).symm))
    refine ⟨a,a+e,ha,hb,ae,be,ne,?_⟩
    intro i
    rcases geom i with all|⟨z,hz,hze,mz,mze⟩
    · exact ⟨all _ ha,all _ hb⟩
    · rcases pair_unique Z e a z card zero sum en ha hb hz hze with h|h
      · subst z; exact ⟨mz,mze⟩
      · subst z; rw [add_assoc,self0,add_zero] at mze; exact ⟨mze,mz⟩
  · have size : 1 < (Z.erase e).card := by
      by_cases inZ : e∈Z
      · rw [Finset.card_erase_of_mem inZ,card]; decide
      · rw [Finset.erase_eq_of_notMem inZ,card]; decide
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp size
    obtain ⟨ae,az⟩ := Finset.mem_erase.mp ha
    obtain ⟨be,bz⟩ := Finset.mem_erase.mp hb
    refine ⟨a,b,az,bz,ae,be,ne,?_⟩
    intro i
    rcases geom i with all|⟨z,hz,hze,_,_⟩
    · exact ⟨all _ az,all _ bz⟩
    · exact False.elim (has ⟨z,hz,hze⟩)

theorem two_heavy (p : Parent C U) (x y : C) (ne : x≠y) (hw : 58≤wt x.val) (hv : 58≤wt y.val) : False := by
  have nz : x.val+y.val ≠ 0 := fun eq => ne (Subtype.ext ((add_eq_zero_iff_eq _ _).mp eq))
  have d := p.distance _ (C.add_mem x.property y.property) nz
  have h : hammingNorm (x.val+y.val)+hammingNorm x.val+hammingNorm y.val ≤ 146 := by
    simp only [norm_eq_sum,←Finset.sum_add_distrib,Pi.add_apply]
    have bound (i : Fin 73) : (x.val i+y.val i).val + (x.val i).val + (y.val i).val ≤ 2 :=
      (by decide : ∀ t v : F, (t+v).val+t.val+v.val ≤ 2) _ _
    have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
    simpa using a
  change 58≤hammingNorm _ at hw hv; omega

theorem s_ne_zero (p : Parent C U) : Intrinsic.sIndex U≠0 := by
  intro s0
  obtain ⟨ch⟩ := chart_exists p
  obtain ⟨Q,hc,al⟩ := aligned_exists p ch
  obtain ⟨e,he,_⟩ := distinguished_e p ch hc
  have en : e≠0 := by intro h; subst e; simp [outer] at he
  have dim := (dim_D p hc).1
  obtain ⟨a,_⟩ := uChart e en dim
  obtain ⟨allD,card,zero,sum⟩ := zero_frame_facts p ch hc al s0 a
  obtain ⟨sites,bs⟩ := enumerate_odd p ch
  have hz (z : Q) := orthogonal_phase p ch z.val (al z (allD z))
  have B (i : Fin 8) (z : Q) (zn : z≠0) :=
    score_bound p ch hc z zn 0 (hz z) (odd ch.a i) (odd_one ch i) (sites i) (bs i)
  have nb (i) (z : Q) (n : normal (sites i) z) : z=0 ∨ z=e := by
    by_contra! h; exact (B i z h.1).2.1 (ordinary_outer p ch hc e he z h.1 h.2) n
  have mb (i) (z : Q) (m : minority (sites i) z) : z=e ∨ z∈zeroFrame Q := by
    by_contra! h
    have zn : z≠0 := by rintro rfl; exact (by decide : ¬(ones (0:Word 5)=1 ∨ ones (0:Word 5)=4)) m
    have q : qbit z.val.val ≠ 0 := fun hq => h.2 (Finset.mem_erase.mpr ⟨zn,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩)
    exact (B i z zn).2.2 (ordinary_outer p ch hc e he z zn h.1) rfl
      ((by decide : ∀ t : F,t≠0 → t=1) _ q) m
  obtain ⟨b,c,bz,cz,be,ce,bc,common⟩ := common_two (zeroFrame Q) e en sites card zero sum dim nb mb
  have heavy (z : Q) (iz : z ∈ zeroFrame Q) (ne : z≠e) (hm : ∀ i,minority (sites i) z) := by
    obtain ⟨zn,q0⟩ := Finset.mem_erase.mp iz
    exact heavy_row p ch hc z zn (ordinary_outer p ch hc e he z zn ne)
      (al z (allD z)) (Finset.mem_filter.mp q0).2 sites bs hm
  obtain ⟨u,hu⟩ := heavy b bz be (fun i => (common i).1)
  obtain ⟨v,hv⟩ := heavy c cz ce (fun i => (common i).2)
  let g := U.prodEquivOfIsCompl Q hc
  have ne : g (u,b) ≠ g (v,c) := fun eq => bc (congrArg Prod.snd (g.injective eq))
  apply two_heavy p (g (u,b)) (g (v,c)) ne
  · change 58 ≤ wt (u.val.val+b.val.val); rwa [add_comm]
  · change 58 ≤ wt (v.val.val+c.val.val); rwa [add_comm]

theorem parent_s_one (p : Parent C U) : Intrinsic.sIndex U=1 :=
  ((s_cases p).resolve_left (s_ne_zero p)).resolve_right (s_ne_two p)

/-- In this implication, the two exceptional positions at s=1
    are the hypothesis `ExceptionalExclusion`. -/
theorem coverage_of_exceptional (h : ExceptionalExclusion) : ParentCoverage :=
  coverage_from_exclusions (fun _ _ p => s_ne_zero p) h
end
end Binary73.Trunk51

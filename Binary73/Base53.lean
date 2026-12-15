import Binary73.Join53
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem groups_certified (j : Oid) : groupOK j=true := by
  exact (by decide +kernel : ∀ q : Oid, groupOK q=true) j

theorem base_from_six {a b c d j k : Oid}
    (h1 : admissible a c j) (h2 : admissible b d j)
    (h3 : admissible a d k) (h4 : admissible b c k) :
    baseA (pairBase a b)=pairMask a b ∧ ∀ l,baseN (pairBase a b) l=residue a b c d j k l := by
  have all := groups_certified j
  obtain ⟨_,h1'⟩ := edge_group h1
  obtain ⟨_,h2'⟩ := edge_group h2
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all (a,c) h1') (b,d) h2'
  have ed := (edge_group h3).1; have ec := (edge_group h4).1
  simp only [joinOK,ed,ec,meet_eq h3,meet_eq h4,beq_self_eq_true,Bool.and_self,ite_true] at ok
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1,fun l =>
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 l (List.mem_finRange _))⟩

theorem physical_base {A B G : Mask} {k tau n} (pr : LocalProfile A B G k tau)
    (v : validMask A ∧ validMask B ∧ validMask G) (cs : Counts k n) :
    ∃ q : BaseId,baseA q=A ∧ ∀ l,n l 1 %4=baseN q l := by
  obtain ⟨o2,m2,_,s2⟩ := ordinary_count_id pr v cs 2 (by decide)
  obtain ⟨o3,m3,_,s3⟩ := ordinary_count_id pr v cs 3 (by decide)
  obtain ⟨o4,m4,_,s4⟩ := ordinary_count_id pr v cs 4 (by decide)
  obtain ⟨o5,m5,_,s5⟩ := ordinary_count_id pr v cs 5 (by decide)
  obtain ⟨o6,m6,_,s6⟩ := ordinary_count_id pr v cs 6 (by decide)
  obtain ⟨o7,m7,_,s7⟩ := ordinary_count_id pr v cs 7 (by decide)
  change omask o2=B at m2; change omask o3=A^^^B at m3
  change omask o4=G at m4; change omask o5=A^^^G at m5
  change omask o6=B^^^G at m6; change omask o7=A^^^B^^^G at m7
  have h24 : admissible o2 o4 o6 := by
    constructor
    · simp only [pairMask,m2,m4,m6]

    · intro l; have ht := cs.triangle l 2 4
      change Tri _ (n l 2) (n l 4) (n l 6) at ht
      simpa only [s2,s4,s6] using ht
  have h35 : admissible o3 o5 o6 := by
    constructor
    · simp only [pairMask,m3,m5,m6]
      apply cube.injective; simp only [cube_xor]; funext t; exact (by decide : ∀ a b g : F, b+g=(a+b)+(a+g)) _ _ _
    · intro l; have ht := cs.triangle l 3 5
      change Tri _ (n l 3) (n l 5) (n l 6) at ht
      simpa only [s3,s5,s6] using ht
  have h25 : admissible o2 o5 o7 := by
    constructor
    · simp only [pairMask,m2,m5,m7]
      apply cube.injective; simp only [cube_xor]; funext t; exact (by decide : ∀ a b g : F, a+b+g=b+(a+g)) _ _ _
    · intro l; have ht := cs.triangle l 2 5
      change Tri _ (n l 2) (n l 5) (n l 7) at ht
      simpa only [s2,s5,s7] using ht
  have h34 : admissible o3 o4 o7 := by
    constructor
    · simp only [pairMask,m3,m4,m7]

    · intro l; have ht := cs.triangle l 3 4
      change Tri _ (n l 3) (n l 4) (n l 7) at ht
      simpa only [s3,s4,s7] using ht
  obtain ⟨am,res⟩ := base_from_six h24 h35 h25 h34
  refine ⟨pairBase o2 o3,?_,?_⟩
  · rw [am,pairMask,m2,m3]; apply cube.injective; simp only [cube_xor]; funext t
    exact (by decide : ∀ a b : F,b+(a+b)=a) _ _
  · intro l
    have sum := cs.total l
    simp only [sevenTotal,s2,s3,s4,s5,s6,s7] at sum
    rw [res,residue]; omega
#print axioms physical_base
end Binary73.Coincident52
import Binary73.F3Cache93

namespace Binary73.F2E1
open BinaryBasics Binary58 CodeArithmetic Leaf50 Trunk51
open F4Std65 (place place_apply place_linear)
open F4Cover67 (chartK chartK_eq)
open F4Bridge68 (oldK)
open F3Phase93 F3Point93 F3Transport93 F3Normalize93 F3Diff93 F3Columns93 F3EPairs93
open F3SharedCols93 F3TypeOptions93 F3Refine93 F3OrdinaryPool93 F3Outer93 F3Cache93
open Coincident52 (label7 labForm labForm_val blockSize fullRow spectral validMask)
open FZero (difference extra)
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/- A packed witness for each unordered F pair and the distinct E slot.
   Nibble x is the OLD point of the new label x. Each witness is checked
   for XOR, bijectivity, K, v and the three dual readings. -/

abbrev Recipe := Fin 8 × Fin 8 × ℕ

def blank : Recipe := (0,0,0)

def book : List (List (List Recipe)) := [
[[blank, blank, (1,2,0xfedcba9876543210), (1,2,0xefdcab9867542310), (1,2,0xfedc7654ba983210), (1,2,0xefdc6754ab982310), (1,2,0xba98fedc76543210), (1,2,0xab98efdc67542310)],
[blank, (2,1,0xfedcba9876543210), blank, (2,1,0xefcdba9867453210), (2,4,0xfedcba9876543210), (2,1,0xdcfe98ba76543210), (2,4,0xefcdba9867453210), (2,1,0xcdef98ba67453210)],
[blank, (1,2,0xcdfeab9845762310), (1,2,0xdcfeba9854763210), blank, (1,2,0xdcfe5476ba983210), (1,2,0xab98cdfe45762310), (1,2,0xba98dcfe54763210), (1,2,0xcdfe4576ab982310)],
[blank, (2,1,0xfedc7654ba983210), (2,4,0xfedc7654ba983210), (2,1,0xdcfe5476ba983210), blank, (2,1,0xefcd7654ab893210), (2,4,0xefcd7654ab893210), (2,1,0xcdef5476ab893210)],
[blank, (1,2,0xcdfe675489ba2310), (1,2,0xdcfe98ba76543210), (1,2,0x89bacdfe67542310), (1,2,0xdcfe765498ba3210), blank, (1,2,0x98badcfe76543210), (1,2,0xcdfe89ba67542310)],
[blank, (2,1,0xba98fedc76543210), (2,4,0xab89fedc67453210), (2,1,0x89abdcfe67453210), (2,4,0xba98fedc76543210), (2,1,0x98badcfe76543210), blank, (2,1,0xab89fedc67453210)],
[blank, (1,2,0x89baefdc45762310), (1,2,0xfedc98ba54763210), (1,2,0xefdc457689ba2310), (1,2,0xfedc547698ba3210), (1,2,0xefdc89ba45762310), (1,2,0x98bafedc54763210), blank]],
[[(1,2,0xcdefba9845673210), blank, blank, (1,2,0xdcefab9854672310), (1,2,0xba98cdef45673210), (1,2,0xdcef5467ab982310), (1,2,0xcdef4567ba983210), (1,2,0xab98dcef54672310)],
[(2,1,0xefdcab9867542310), blank, (2,1,0xfecdab9876452310), blank, (2,1,0xdcef98ab67542310), (2,4,0xefdcab9867542310), (2,1,0xcdfe98ab76452310), (2,4,0xfecdab9876452310)],
[(1,2,0xcdef765489ab3210), blank, (1,2,0x89abcdef76543210), (1,2,0xdcef98ab67542310), blank, (1,2,0xdcef675498ab2310), (1,2,0xcdef89ab76543210), (1,2,0x98abdcef67542310)],
[(2,1,0xefdc6754ab982310), blank, (2,1,0xdcef5467ab982310), (2,4,0xefdc6754ab982310), (2,1,0xfecd6754ba892310), blank, (2,1,0xcdfe5467ba892310), (2,4,0xfecd6754ba892310)],
[(1,2,0x89abfedc45673210), blank, (1,2,0xfedc456789ab3210), (1,2,0xefdc98ab54672310), (1,2,0xfedc89ab45673210), (1,2,0xefdc546798ab2310), blank, (1,2,0x98abefdc54672310)],
[(2,1,0xab98efdc67542310), blank, (2,1,0x89badcef76452310), (2,4,0xba89efdc76452310), (2,1,0x98abdcef67542310), (2,4,0xab98efdc67542310), (2,1,0xba89efdc76452310), blank]],
[[(1,2,0xefcdba9867453210), (1,2,0xfecdab9876452310), blank, blank, (1,2,0xba98efcd67453210), (1,2,0xab98fecd76452310), (1,2,0xefcd6745ba983210), (1,2,0xfecd7645ab982310)],
[(2,4,0xab89efcd76543210), (2,1,0x89abcdef76543210), blank, (2,1,0xba98efcd67453210), blank, (2,1,0xab89efcd76543210), (2,4,0xba98efcd67453210), (2,1,0x98bacdef67453210)],
[(1,2,0xefcd98ba45673210), (1,2,0xfecd546789ba2310), blank, (1,2,0x89bafecd54672310), (1,2,0x98baefcd45673210), blank, (1,2,0xefcd456798ba3210), (1,2,0xfecd89ba54672310)],
[(2,4,0xefcd6745ba983210), (2,1,0xcdef4567ba983210), blank, (2,1,0xefcd6745ba983210), (2,4,0xfedc6745ab893210), (2,1,0xdcfe4567ab893210), blank, (2,1,0xfedc6745ab893210)],
[(1,2,0xcdef98ba67453210), (1,2,0x89badcef76452310), blank, (1,2,0xdcef764589ba2310), (1,2,0x98bacdef67453210), (1,2,0xdcef89ba76452310), (1,2,0xcdef674598ba3210), blank]],
[[(1,2,0xefcd547689ab3210), (1,2,0xfecd98ab45762310), (1,2,0x89abefcd54763210), blank, blank, (1,2,0x98abfecd45762310), (1,2,0xefcd89ab54763210), (1,2,0xfecd457698ab2310)],
[(2,1,0x89bacdfe67542310), (2,4,0xba89fecd67542310), (2,1,0xab98fecd76452310), blank, (2,1,0xba89fecd67542310), blank, (2,1,0x98abcdfe76452310), (2,4,0xab98fecd76452310)],
[(1,2,0x89abdcfe67453210), (1,2,0xcdfe98ab76452310), (1,2,0xdcfe674589ab3210), blank, (1,2,0xdcfe89ab67453210), (1,2,0x98abcdfe76452310), blank, (1,2,0xcdfe764598ab2310)],
[(2,1,0xcdfe4576ab982310), (2,4,0xfecd7645ab982310), (2,1,0xfecd7645ab982310), blank, (2,1,0xdcef4576ba892310), (2,4,0xefdc7645ba892310), (2,1,0xefdc7645ba892310), blank]],
[[(1,2,0xefcd7654ab893210), (1,2,0xfecd6754ba892310), (1,2,0xab89efcd76543210), (1,2,0xba89fecd67542310), blank, blank, (1,2,0xefcdab8976543210), (1,2,0xfecdba8967542310)],
[(2,4,0xefcdab8976543210), (2,1,0xcdef89ab76543210), (2,4,0xfedcab8967453210), (2,1,0xdcfe89ab67453210), blank, (2,1,0xefcdab8976543210), blank, (2,1,0xfedcab8967453210)],
[(1,2,0xcdef5476ab893210), (1,2,0xba89dcef45762310), (1,2,0xab89cdef54763210), (1,2,0xdcef4576ba892310), blank, (1,2,0xdcefba8945762310), (1,2,0xcdefab8954763210), blank]],
[[(1,2,0xab89dcfe45673210), (1,2,0xcdfe5467ba892310), (1,2,0xdcfe4567ab893210), (1,2,0xba89cdfe54672310), (1,2,0xdcfeab8945673210), blank, blank, (1,2,0xcdfeba8954672310)],
[(2,1,0xcdfe89ba67542310), (2,4,0xfecdba8967542310), (2,1,0xdcef89ba76452310), (2,4,0xefdcba8976452310), (2,1,0xfecdba8967542310), blank, (2,1,0xefdcba8976452310), blank]],
[[(1,2,0xab89fedc67453210), (1,2,0xba89efdc76452310), (1,2,0xfedc6745ab893210), (1,2,0xefdc7645ba892310), (1,2,0xfedcab8967453210), (1,2,0xefdcba8976452310), blank, blank]]]

def pick (i j k : Fin 8) : Recipe :=
  let row := (book[i.val]?).getD []
  let col := (row[j.val - i.val - 1]?).getD []
  (col[k.val]?).getD blank

def atCode (n : ℕ) (x : Label) : Label :=
  ⟨(n >>> (4*x.val)) % 16, Nat.mod_lt _ (by decide)⟩

abbrev Shape (r s : Fin 8) : Prop :=
  (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) ∨ (r = 2 ∧ s = 4)

abbrev Pull (n : ℕ) (i t : Fin 8) : Prop :=
  ∀ x : Label, bit (oddLabel i) (atCode n x) = bit (oddLabel t) x

abbrev Law (i j k : Fin 8) (c : Recipe) : Prop :=
  let m := atCode c.2.2
  Shape c.1 c.2.1 ∧ m 0 = 0 ∧ m 1 = 1 ∧
  (∀ x : Label, x ∈ ({0,1,2,3} : Finset Label) → m x ∈ ({0,1,2,3} : Finset Label)) ∧
  (∀ x : Label, ∃ y : Label, m y = x) ∧
  (∀ x y : Label, m (x ^^^ y) = m x ^^^ m y) ∧
  ((Pull c.2.2 i 0 ∧ Pull c.2.2 j c.1) ∨ (Pull c.2.2 j 0 ∧ Pull c.2.2 i c.1)) ∧
  Pull c.2.2 k c.2.1

abbrev Part (i : Fin 8) : Prop :=
  ∀ j k : Fin 8, i < j → k ≠ i → k ≠ j → Law i j k (pick i j k)

private theorem part0 : Part 0 := by decide +kernel
private theorem part1 : Part 1 := by decide +kernel
private theorem part2 : Part 2 := by decide +kernel
private theorem part3 : Part 3 := by decide +kernel
private theorem part4 : Part 4 := by decide +kernel
private theorem part5 : Part 5 := by decide +kernel
private theorem part6 : Part 6 := by decide +kernel
private theorem part7 : Part 7 := by decide +kernel

theorem book_checked (i : Fin 8) : Part i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 :=
    (by decide : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) i
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7

def pattern (r s t : Fin 8) : Kind :=
  if t = 0 ∨ t = r then .F else if t = s then .E else .T

theorem marked (tag : Fin 8 → Kind) (two : tally tag .F = 2) (one : tally tag .E = 1) :
    ∃ i j k : Fin 8, i < j ∧ k ≠ i ∧ k ≠ j ∧
      (∀ t, tag t = .F ↔ t = i ∨ t = j) ∧ (∀ t, tag t = .E ↔ t = k) := by
  unfold tally at two one
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp two
  obtain ⟨k,ek⟩ := Finset.card_eq_one.mp one
  have ef (t : Fin 8) : tag t = .F ↔ t = u ∨ t = v := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = .F) ↔ t = u ∨ t = v := by
      rw [eq,Finset.mem_insert,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  have ee (t : Fin 8) : tag t = .E ↔ t = k := by
    have m : t ∈ Finset.univ.filter (fun a => tag a = .E) ↔ t = k := by
      rw [ek,Finset.mem_singleton]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using m
  have h : ¬ (k = u ∨ k = v) := by
    intro a
    have eq' := ((ef k).mpr a).symm.trans ((ee k).mpr rfl)
    cases eq'
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨u,v,k,lt,fun z => h (.inl z),fun z => h (.inr z),ef,ee⟩
  · exact ⟨v,u,k,lt,fun z => h (.inr z),fun z => h (.inl z),fun t => (ef t).trans or_comm,ee⟩

open scoped Classical
noncomputable section
variable {C : BinaryCode 73} {U : Submodule F C} {ch : Chart C U} {pos : Position C U}

structure Stable (ch : Chart C U) (G : Word 4 ≃ᵃ[F] Word 4) : Prop where
  fixes : G.linear (smallWord 1) = smallWord 1
  into : ∀ {x}, x ∈ oldK ch → G.linear x ∈ oldK ch

private theorem word_xor (ch : Chart C U) (i j : Label) :
    smallWord (i ^^^ j) = smallWord i + smallWord j := by
  apply ch.a.injective
  rw [map_add]
  exact chart_xor ch.a i j

theorem realize (p : Parent C U) (ch : Chart C U) {i j k : Fin 8} {c : Recipe}
    (ok : Law i j k c) :
    ∃ G : Word 4 ≃ᵃ[F] Word 4, Stable ch G ∧
      ∀ x : Label, G.linear (smallWord x) = smallWord (atCode c.2.2 x) := by
  obtain ⟨_,h0,h1,hK,surj,hadd,_,_⟩ := ok
  let m := atCode c.2.2
  let f (x : Word 4) := smallWord (m (Example50.enumSmall.symm x))
  have readF (i : Label) : f (smallWord i) = smallWord (m i) := by
    change smallWord (m (Example50.enumSmall.symm (Example50.enumSmall i))) = _
    rw [Equiv.symm_apply_apply]
  have addF (x y : Word 4) : f (x+y) = f x + f y := by
    obtain ⟨a,rfl⟩ := Example50.enumSmall.surjective x
    obtain ⟨b,rfl⟩ := Example50.enumSmall.surjective y
    change f (smallWord a + smallWord b) = f (smallWord a) + f (smallWord b)
    rw [← word_xor ch a b, readF (a ^^^ b), readF a, readF b]
    unfold m
    rw [hadd a b,word_xor ch]
  have zeroF : f 0 = 0 := by
    have e := readF 0
    unfold m at e
    rw [h0, show smallWord 0 = 0 by decide] at e
    exact e
  let L : Word 4 →ₗ[F] Word 4 :=
    { toFun := f
      map_add' := addF
      map_smul' := by
        intro r x
        change f (r • x) = r • f x
        rcases (by decide : ∀ r : F, r = 0 ∨ r = 1) r with rfl | rfl <;> simp [zeroF] }
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨a,rfl⟩ := Example50.enumSmall.surjective y
    obtain ⟨b,hb⟩ := surj a
    exact ⟨smallWord b, (readF b).trans (congrArg smallWord hb)⟩
  let M := LinearEquiv.ofBijective L (Finite.surjective_iff_bijective.mp sur)
  refine ⟨place M 0,⟨(readF 1).trans (congrArg smallWord h1),?_⟩,readF⟩
  intro x hx
  rw [oldK,chartK_eq p ch] at hx ⊢
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨m a,hK a ha,(readF a).symm⟩

theorem recover_index {G : Word 4 ≃ᵃ[F] Word 4} {idx : Fin 8 ≃ Fin 8}
    (dual : ∀ t, DualMatch G t (idx t)) {n : ℕ}
    (readG : ∀ x : Label, G.linear (smallWord x) = smallWord (atCode n x))
    {i t : Fin 8} (h : Pull n i t) : idx t = i := by
  have eq : lin (oddLabel (idx t)) = lin (oddLabel i) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := G.linear.surjective y
    obtain ⟨a,rfl⟩ := Example50.enumSmall.surjective x
    change lin (oddLabel (idx t)) (G.linear (smallWord a)) = lin (oddLabel i) (G.linear (smallWord a))
    rw [dual_read (dual t),readG,lin_dot,lin_dot]
    exact (h a).symm
  have lab : oddLabel (idx t) = oddLabel i := dualEnum.injective eq
  exact (by decide +kernel : ∀ x y : Fin 8, oddLabel x = oddLabel y → x = y) _ _ lab

theorem charts (p : Parent C U) (fam : Family pos ch)
    (two : tally fam.tag .F = 2) (one : tally fam.tag .E = 1) :
    ∃ (r s : Fin 8) (G : Word 4 ≃ᵃ[F] Word 4) (idx : Fin 8 ≃ Fin 8),
      Shape r s ∧ Stable ch G ∧ (∀ t, DualMatch G t (idx t)) ∧
      ∀ t, fam.tag (idx t) = pattern r s t := by
  obtain ⟨i,j,k,lt,ki,kj,hF,hE⟩ := marked fam.tag two one
  let c := pick i j k
  have ok : Law i j k c := book_checked i j k lt ki kj
  obtain ⟨G,st,readG⟩ := realize p ch ok
  obtain ⟨idx,dual⟩ := odd_equiv G st.fixes
  obtain ⟨shape,_,_,_,_,_,hf,he⟩ := ok
  refine ⟨c.1,c.2.1,G,idx,shape,st,dual,?_⟩
  intro t
  have ef : fam.tag (idx t) = .F ↔ t = 0 ∨ t = c.1 := by
    rw [hF]
    rcases hf with ⟨hi,hj⟩|⟨hj,hi⟩
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff]
    · rw [← recover_index dual readG hi,← recover_index dual readG hj,
        idx.injective.eq_iff,idx.injective.eq_iff,or_comm]
  have ee : fam.tag (idx t) = .E ↔ t = c.2.1 := by
    rw [hE,← recover_index dual readG he,idx.injective.eq_iff]
  unfold pattern
  split_ifs with a b
  · exact ef.mpr a
  · exact ee.mpr b
  · cases eq : fam.tag (idx t) with
    | F => exact (a (ef.mp eq)).elim
    | E => exact (b (ee.mp eq)).elim
    | T => rfl

#check book_checked
#check marked
#check realize
#check recover_index
#check charts
#print axioms book_checked
#print axioms marked
#print axioms realize
#print axioms recover_index
#print axioms charts

end
end Binary73.F2E1

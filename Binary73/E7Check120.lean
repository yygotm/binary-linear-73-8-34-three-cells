import Binary73.E7ETable120
import Binary73.E5Rows118
import Binary73.E5Shared118
import Binary73.E5Bands118
import Binary73.F1Tables113
import Binary73.F2Check100
import Binary73.F2Rows101
import Binary73.F2Check101
import Binary73.F3Refine93
import Binary73.F3OrdinaryPool93
import Binary73.F3Outer93
import Binary73.E7KeysA120
import Binary73.E7KeysB120
import Binary73.E7KeysC120
import Binary73.E7KeysD120
import Binary73.E7TableA120
import Binary73.E7TableB120
import Binary73.E7TableC120
import Binary73.E7TableD120
import Binary73.E7TableE120
import Binary73.E7TableF120
import Binary73.E7TableG120
import Binary73.E7TableH120

namespace Binary73.E7T1
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def stores : List (List Binary73.F2E2.Key) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19]
def survivors : List Binary73.F2E2.Key := stores.flatten

def compareRows (nf ne : Fin 7 → ℕ) (f e : Binary73.F2E2.Line) : Bool :=
  Binary73.F2E1.missing (Binary73.F2E1.baseBits nf ne f.1 e.1) || Binary73.F3Outer93.masksBC.all fun c =>
    Binary73.F2E1.missing (Binary73.F2E1.allBits nf ne f.1 e.1 c) || decide ((f,e,c) ∈ survivors)

def screen (f e : Binary73.F2E2.Line) : Bool :=
  match Binary73.F3OrdinaryPool93.decodeSeven f.2.1, Binary73.F3OrdinaryPool93.decodeSeven e.2.1 with
  | some nf, some ne => compareRows nf ne f e
  | _, _ => false

def groupOK (es fs : List Binary73.F2E2.Line) : Bool :=
  fs.all fun f => es.all (screen f)

def Checked : Prop :=
  ∀ f ∈ Binary73.E5T3.fList, ∀ e ∈ blocks.flatten, screen f e = true

variable {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {picks : Binary73.F3Refine93.Picks}

theorem listed (data : Binary73.E5T3.Joint 0 0 0 a b c x picks) (ok : Checked) :
    Binary73.F2E2.readKey a b c x ∈ survivors := by
  have pass := ok _ data.first _ (Binary73.E7T1.e_mem data.second)
  simp only [screen,Binary73.F2E2.packed,Binary73.F3OrdinaryPool93.decode_ofFn] at pass
  have cmp : compareRows (x 0).counts (x 1).counts (Binary73.F2E2.packed a (x 0)) (Binary73.F2E2.packed b (x 1)) = true := pass
  unfold compareRows at cmp
  have start : Binary73.F2E1.missing (Binary73.F2E1.baseBits (x 0).counts (x 1).counts a b) ≠ true :=
    Binary73.F2E1.has_bit picks (fun i => (Binary73.E5T3.shared_bit data i).1)
  have cols : Binary73.F2E1.missing (Binary73.F2E1.allBits (x 0).counts (x 1).counts a b c) ≠ true :=
    Binary73.F2E1.has_bit picks (fun i => (Binary73.E5T3.shared_bit data i).2)
  have allC := (Bool.or_eq_true_iff.mp cmp).resolve_left start
  have step := List.all_eq_true.mp allC c data.third
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp step).resolve_left cols)

theorem join_halves {xs ys fs : List Binary73.F2E2.Line}
    (left : groupOK xs fs = true) (right : groupOK ys fs = true) :
    groupOK (xs ++ ys) fs = true := by
  unfold groupOK at left right ⊢
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact List.all_eq_true.mp (List.all_eq_true.mp left f hf) e h
  · exact List.all_eq_true.mp (List.all_eq_true.mp right f hf) e h

theorem join_blocks (fs : List Binary73.F2E2.Line)
    (h0 : groupOK es0 fs = true)
    (h1 : groupOK es1 fs = true)
    (h2 : groupOK es2 fs = true)
    (h3 : groupOK es3 fs = true)
    (h4 : groupOK es4 fs = true)
    (h5 : groupOK es5 fs = true)
    (h6 : groupOK es6 fs = true)
    (h7 : groupOK es7 fs = true) :
    groupOK blocks.flatten fs = true := by
  have good : ∀ es ∈ blocks, groupOK es fs = true := by
    intro es mem
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  unfold groupOK at good ⊢
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨es,mem,inside⟩ := List.mem_flatten.mp he
  exact List.all_eq_true.mp (List.all_eq_true.mp (good es mem) f hf) e inside

def BandOK (bs : List (Fin 256)) : Prop :=
  ∀ f ∈ Binary73.E5T3.fBand bs, ∀ e ∈ blocks.flatten, screen f e = true

theorem join_chunks {bs : List (Fin 256)} {chunks : List (List Binary73.F2E2.Line)}
    (eq : Binary73.E5T3.fBand bs = chunks.flatten)
    (ok : ∀ fs ∈ chunks, groupOK blocks.flatten fs = true) :
    BandOK bs := by
  intro f hf e he
  rw [eq] at hf
  obtain ⟨fs,mem,hit⟩ := List.mem_flatten.mp hf
  have a := ok fs mem
  unfold groupOK at a
  exact List.all_eq_true.mp (List.all_eq_true.mp a f hit) e he

theorem assemble_bands (all : ∀ bs ∈ Binary73.F1E7.bands, BandOK bs) : Checked := by
  intro f hf e he
  obtain ⟨bs,mem,hit⟩ := Binary73.E5T3.f_mem hf
  exact all bs mem f hit e he

#check Binary73.E7T1.stores
#check Binary73.E7T1.survivors
#check Binary73.E7T1.compareRows
#check Binary73.E7T1.screen
#check Binary73.E7T1.groupOK
#check Binary73.E7T1.Checked
#check Binary73.E7T1.listed
#check Binary73.E7T1.join_halves
#check Binary73.E7T1.join_blocks
#check Binary73.E7T1.BandOK
#check Binary73.E7T1.join_chunks
#check Binary73.E7T1.assemble_bands

#print axioms Binary73.E7T1.stores
#print axioms Binary73.E7T1.survivors
#print axioms Binary73.E7T1.compareRows
#print axioms Binary73.E7T1.screen
#print axioms Binary73.E7T1.groupOK
#print axioms Binary73.E7T1.Checked
#print axioms Binary73.E7T1.listed
#print axioms Binary73.E7T1.join_halves
#print axioms Binary73.E7T1.join_blocks
#print axioms Binary73.E7T1.BandOK
#print axioms Binary73.E7T1.join_chunks
#print axioms Binary73.E7T1.assemble_bands

end Binary73.E7T1

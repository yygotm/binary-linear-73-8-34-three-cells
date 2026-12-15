import Binary73.F2Chart103
import Binary73.E6ETable119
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
import Binary73.E6KeysA119
import Binary73.E6KeysB119
import Binary73.E6KeysC119
import Binary73.E6KeysD119
import Binary73.E6KeysE119
import Binary73.E6KeysF119
import Binary73.E6KeysG119
import Binary73.E6TableA119
import Binary73.E6TableB119
import Binary73.E6TableC119
import Binary73.E6TableD119
import Binary73.E6TableE119
import Binary73.E6TableF119
import Binary73.E6TableG119
import Binary73.E6TableH119

namespace Binary73.E6T2
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def stores : List (List Binary73.F2E2.Key) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40,block41,block42]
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

variable {s : Fin 8} {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {picks : Binary73.F3Refine93.Picks}

theorem listed (sh : Binary73.F2E6.Shape s) (data : Binary73.E5T3.Joint 0 s s a b c x picks) (ok : Checked) :
    Binary73.F2E2.readKey a b c x ∈ survivors := by
  have pass := ok _ data.first _ (e_mem sh data.second)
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

theorem join_blocks (fs : List Binary73.F2E2.Line)
    (h1a : groupOK es1a fs = true)
    (h1b : groupOK es1b fs = true)
    (h1c : groupOK es1c fs = true)
    (h1d : groupOK es1d fs = true)
    (h2a : groupOK es2a fs = true)
    (h2b : groupOK es2b fs = true)
    (h2c : groupOK es2c fs = true)
    (h2d : groupOK es2d fs = true) :
    groupOK blocks.flatten fs = true := by
  have good : ∀ es ∈ blocks, groupOK es fs = true := by
    intro es mem
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1a
    · exact h1b
    · exact h1c
    · exact h1d
    · exact h2a
    · exact h2b
    · exact h2c
    · exact h2d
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

#check Binary73.E6T2.stores
#check Binary73.E6T2.survivors
#check Binary73.E6T2.compareRows
#check Binary73.E6T2.screen
#check Binary73.E6T2.groupOK
#check Binary73.E6T2.Checked
#check Binary73.E6T2.listed
#check Binary73.E6T2.join_blocks
#check Binary73.E6T2.BandOK
#check Binary73.E6T2.join_chunks
#check Binary73.E6T2.assemble_bands

#print axioms Binary73.E6T2.stores
#print axioms Binary73.E6T2.survivors
#print axioms Binary73.E6T2.compareRows
#print axioms Binary73.E6T2.screen
#print axioms Binary73.E6T2.groupOK
#print axioms Binary73.E6T2.Checked
#print axioms Binary73.E6T2.listed
#print axioms Binary73.E6T2.join_blocks
#print axioms Binary73.E6T2.BandOK
#print axioms Binary73.E6T2.join_chunks
#print axioms Binary73.E6T2.assemble_bands

end Binary73.E6T2

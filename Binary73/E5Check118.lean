import Binary73.E5Book118
import Binary73.E5Bands118
import Binary73.E5KeysA118
import Binary73.E5KeysB118
import Binary73.E5KeysC118
import Binary73.E5KeysD118
import Binary73.E5Rows118
import Binary73.E5Shared118
import Binary73.F1Tables113
import Binary73.F2Check100
import Binary73.F2Rows101
import Binary73.F2Check101
import Binary73.F3Refine93
import Binary73.F3OrdinaryPool93
import Binary73.F3Outer93

namespace Binary73.E5T3
set_option maxHeartbeats 22000000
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
  ∀ f ∈ Binary73.E5T3.fList, ∀ e ∈ es012 ++ es024, screen f e = true

variable {s h w : Fin 8} {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {picks : Binary73.F3Refine93.Picks}

theorem listed (sh : (s,h,w) ∈ Binary73.E5T3.triples) (data : Binary73.E5T3.Joint s h w a b c x picks) (ok : Checked) :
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

def BandOK (bs : List (Fin 256)) : Prop :=
  ∀ f ∈ fBand bs, ∀ e ∈ es012 ++ es024, screen f e = true

theorem join_chunks {bs : List (Fin 256)} {chunks : List (List Binary73.F2E2.Line)}
    (eq : fBand bs = chunks.flatten)
    (ok : ∀ fs ∈ chunks, groupOK es012 fs = true ∧ groupOK es024 fs = true) :
    BandOK bs := by
  intro f hf e he
  rw [eq] at hf
  obtain ⟨fs,mem,hit⟩ := List.mem_flatten.mp hf
  obtain ⟨a,b⟩ := ok fs mem
  unfold groupOK at a b
  rcases List.mem_append.mp he with h|h
  · exact List.all_eq_true.mp (List.all_eq_true.mp a f hit) e h
  · exact List.all_eq_true.mp (List.all_eq_true.mp b f hit) e h

theorem assemble_bands (all : ∀ bs ∈ Binary73.F1E7.bands, BandOK bs) : Checked := by
  intro f hf e he
  obtain ⟨bs,mem,hit⟩ := Binary73.E5T3.f_mem hf
  exact all bs mem f hit e he

#check Binary73.E5T3.stores
#check Binary73.E5T3.survivors
#check Binary73.E5T3.compareRows
#check Binary73.E5T3.screen
#check Binary73.E5T3.groupOK
#check Binary73.E5T3.Checked
#check Binary73.E5T3.listed
#check Binary73.E5T3.BandOK
#check Binary73.E5T3.join_chunks
#check Binary73.E5T3.assemble_bands

#print axioms Binary73.E5T3.stores
#print axioms Binary73.E5T3.survivors
#print axioms Binary73.E5T3.compareRows
#print axioms Binary73.E5T3.screen
#print axioms Binary73.E5T3.groupOK
#print axioms Binary73.E5T3.Checked
#print axioms Binary73.E5T3.listed
#print axioms Binary73.E5T3.BandOK
#print axioms Binary73.E5T3.join_chunks
#print axioms Binary73.E5T3.assemble_bands

end Binary73.E5T3

import Binary73.F1Book116
import Binary73.F1ETable116
import Binary73.F1KeysA116
import Binary73.F1KeysB116
import Binary73.F1KeysC116
import Binary73.F1KeysD116
import Binary73.F1Rows116
import Binary73.F1Shared116
import Binary73.F1Tables113
import Binary73.F2Check100
import Binary73.F2Rows101
import Binary73.F2Check101
import Binary73.F3Refine93
import Binary73.F3OrdinaryPool93
import Binary73.F3Outer93
import Binary73.F1TableA116
import Binary73.F1TableB116
import Binary73.F1TableC116
import Binary73.F1TableD116
import Binary73.F1TableE116
import Binary73.F1TableF116

namespace Binary73.F1E5
set_option maxHeartbeats 21000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def stores : List (List Binary73.F2E2.Key) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25]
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
  ∀ f ∈ Binary73.F2E2.fList 0, ∀ e ∈ blocks.flatten, screen f e = true

variable {s h : Fin 8} {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {picks : Binary73.F3Refine93.Picks}

theorem listed (sh : (s,h) ∈ Binary73.F1E5.pairs) (data : Joint s h a b c x picks) (ok : Checked) :
    Binary73.F2E2.readKey a b c x ∈ survivors := by
  have pass := ok _ data.first _ (e_mem sh data.second)
  simp only [screen,Binary73.F2E2.packed,Binary73.F3OrdinaryPool93.decode_ofFn] at pass
  have cmp : compareRows (x 0).counts (x 1).counts (Binary73.F2E2.packed a (x 0)) (Binary73.F2E2.packed b (x 1)) = true := pass
  unfold compareRows at cmp
  have start : Binary73.F2E1.missing (Binary73.F2E1.baseBits (x 0).counts (x 1).counts a b) ≠ true :=
    Binary73.F2E1.has_bit picks (fun i => (shared_bit data i).1)
  have cols : Binary73.F2E1.missing (Binary73.F2E1.allBits (x 0).counts (x 1).counts a b c) ≠ true :=
    Binary73.F2E1.has_bit picks (fun i => (shared_bit data i).2)
  have allC := (Bool.or_eq_true_iff.mp cmp).resolve_left start
  have step := List.all_eq_true.mp allC c data.third
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp step).resolve_left cols)

theorem join_blocks (fs : List Binary73.F2E2.Line)
    (h12a : groupOK es12a fs = true)
    (h12b : groupOK es12b fs = true)
    (h13a : groupOK es13a fs = true)
    (h13b : groupOK es13b fs = true)
    (h24a : groupOK es24a fs = true)
    (h24b : groupOK es24b fs = true) :
    groupOK blocks.flatten fs = true := by
  have good : ∀ es ∈ blocks, groupOK es fs = true := by
    intro es mem
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h12a
    · exact h12b
    · exact h13a
    · exact h13b
    · exact h24a
    · exact h24b
  unfold groupOK at good ⊢
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨es,mem,inside⟩ := List.mem_flatten.mp he
  exact List.all_eq_true.mp (List.all_eq_true.mp (good es mem) f hf) e inside

theorem assemble_groups
    (good : ∀ chunk ∈ Binary73.F1E7.groups, groupOK blocks.flatten chunk = true) :
    Checked := by
  unfold groupOK at good
  intro f h1 e h2
  rw [Binary73.F1E7.f_exact] at h1
  obtain ⟨chunk,mem,inside⟩ := List.mem_flatten.mp h1
  exact List.all_eq_true.mp (List.all_eq_true.mp (good chunk mem) f inside) e h2

#check Binary73.F1E5.stores
#check Binary73.F1E5.survivors
#check Binary73.F1E5.compareRows
#check Binary73.F1E5.screen
#check Binary73.F1E5.groupOK
#check Binary73.F1E5.Checked
#check Binary73.F1E5.listed
#check Binary73.F1E5.join_blocks
#check Binary73.F1E5.assemble_groups

#print axioms Binary73.F1E5.stores
#print axioms Binary73.F1E5.survivors
#print axioms Binary73.F1E5.compareRows
#print axioms Binary73.F1E5.screen
#print axioms Binary73.F1E5.groupOK
#print axioms Binary73.F1E5.Checked
#print axioms Binary73.F1E5.listed
#print axioms Binary73.F1E5.join_blocks
#print axioms Binary73.F1E5.assemble_groups

end Binary73.F1E5

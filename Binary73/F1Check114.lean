import Binary73.F1Book114
import Binary73.F1ETable114
import Binary73.F1Tables113
import Binary73.F2Check100
import Binary73.F2Rows101
import Binary73.F2Check101
import Binary73.F2Rows102
import Binary73.F2Check102
import Binary73.F3Refine93
import Binary73.F3OrdinaryPool93
import Binary73.F3Outer93

namespace Binary73.F1E3
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- The key includes both full rows, the two count vectors and the third mask. -/
def key0 : Binary73.F2E2.Key := ((92,[1,3,2,3,1,3,1],[1,0,3,1,0,0,1,0,1,0,0,0,0,0,1,0]),(92,[3,1,4,1,3,1,3],[0,5,0,0,0,2,3,0,3,0,0,2,0,2,3,0]),0)
def key1 : Binary73.F2E2.Key := ((92,[1,3,2,3,1,3,1],[1,0,3,1,0,0,1,0,1,0,0,0,0,0,1,0]),(92,[3,1,4,1,3,1,3],[0,5,0,0,0,2,3,0,3,0,0,2,0,2,3,0]),92)
def key2 : Binary73.F2E2.Key := ((116,[1,3,1,3,2,3,1],[1,0,3,1,1,0,0,0,0,0,1,0,0,0,1,0]),(116,[3,1,3,1,4,1,3],[0,5,0,0,3,0,0,2,0,2,3,0,0,2,3,0]),0)
def key3 : Binary73.F2E2.Key := ((116,[1,3,1,3,2,3,1],[1,0,3,1,1,0,0,0,0,0,1,0,0,0,1,0]),(116,[3,1,3,1,4,1,3],[0,5,0,0,3,0,0,2,0,2,3,0,0,2,3,0]),116)
def key4 : Binary73.F2E2.Key := ((212,[1,3,1,3,1,3,2],[1,0,3,1,0,0,1,0,0,0,1,0,1,0,0,0]),(212,[3,1,3,1,3,1,4],[0,5,0,0,0,2,3,0,0,2,3,0,3,0,0,2]),0)
def key5 : Binary73.F2E2.Key := ((212,[1,3,1,3,1,3,2],[1,0,3,1,0,0,1,0,0,0,1,0,1,0,0,0]),(212,[3,1,3,1,3,1,4],[0,5,0,0,0,2,3,0,0,2,3,0,3,0,0,2]),212)
def key6 : Binary73.F2E2.Key := ((252,[2,3,3,3,3,3,3],[3,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,1,1,1,1,1,1],[0,0,0,5,0,2,3,0,0,2,3,0,0,2,3,0]),0)
def key7 : Binary73.F2E2.Key := ((252,[2,3,3,3,3,3,3],[3,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0]),(252,[0,1,1,1,1,1,1],[0,0,0,5,0,2,3,0,0,2,3,0,0,2,3,0]),252)

def survivors : List Binary73.F2E2.Key := [key0,key1,key2,key3,key4,key5,key6,key7]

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

variable {s h w : Fin 8} {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {picks : Binary73.F3Refine93.Picks}

theorem listed (sh : (s,h,w) ∈ triples) (data : Binary73.F2E3.Joint 0 s h w a b c x picks) (ok : Checked) :
    Binary73.F2E2.readKey a b c x ∈ survivors := by
  have pass := ok _ data.first _ (e_mem sh data.second)
  simp only [screen,Binary73.F2E2.packed,Binary73.F3OrdinaryPool93.decode_ofFn] at pass
  have cmp : compareRows (x 0).counts (x 1).counts (Binary73.F2E2.packed a (x 0)) (Binary73.F2E2.packed b (x 1)) = true := pass
  unfold compareRows at cmp
  have start : Binary73.F2E1.missing (Binary73.F2E1.baseBits (x 0).counts (x 1).counts a b) ≠ true :=
    Binary73.F2E1.has_bit picks (fun i => (Binary73.F2E3.shared_bit data i).1)
  have cols : Binary73.F2E1.missing (Binary73.F2E1.allBits (x 0).counts (x 1).counts a b c) ≠ true :=
    Binary73.F2E1.has_bit picks (fun i => (Binary73.F2E3.shared_bit data i).2)
  have allC := (Bool.or_eq_true_iff.mp cmp).resolve_left start
  have step := List.all_eq_true.mp allC c data.third
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp step).resolve_left cols)

theorem join_blocks (fs : List Binary73.F2E2.Line)
    (h123 : groupOK es123 fs = true)
    (h124 : groupOK es124 fs = true)
    (h125 : groupOK es125 fs = true)
    (h135 : groupOK es135 fs = true)
    (h246 : groupOK es246 fs = true) :
    groupOK blocks.flatten fs = true := by
  have good : ∀ es ∈ blocks, groupOK es fs = true := by
    intro es mem
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact h123
    · exact h124
    · exact h125
    · exact h135
    · exact h246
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

#check Binary73.F1E3.key0
#check Binary73.F1E3.key1
#check Binary73.F1E3.key2
#check Binary73.F1E3.key3
#check Binary73.F1E3.key4
#check Binary73.F1E3.key5
#check Binary73.F1E3.key6
#check Binary73.F1E3.key7
#check Binary73.F1E3.survivors
#check Binary73.F1E3.compareRows
#check Binary73.F1E3.screen
#check Binary73.F1E3.groupOK
#check Binary73.F1E3.Checked
#check Binary73.F1E3.listed
#check Binary73.F1E3.join_blocks
#check Binary73.F1E3.assemble_groups

#print axioms Binary73.F1E3.key0
#print axioms Binary73.F1E3.key1
#print axioms Binary73.F1E3.key2
#print axioms Binary73.F1E3.key3
#print axioms Binary73.F1E3.key4
#print axioms Binary73.F1E3.key5
#print axioms Binary73.F1E3.key6
#print axioms Binary73.F1E3.key7
#print axioms Binary73.F1E3.survivors
#print axioms Binary73.F1E3.compareRows
#print axioms Binary73.F1E3.screen
#print axioms Binary73.F1E3.groupOK
#print axioms Binary73.F1E3.Checked
#print axioms Binary73.F1E3.listed
#print axioms Binary73.F1E3.join_blocks
#print axioms Binary73.F1E3.assemble_groups

end Binary73.F1E3

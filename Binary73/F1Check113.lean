import Binary73.F2Rows101
import Binary73.F2Check101
import Binary73.F2Rows103
import Binary73.F3EPairs93
import Binary73.F3Refine93
import Binary73.F3OrdinaryPool93
import Binary73.F3Outer93
import Binary73.F3Test93

namespace Binary73.F1E7
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- Candidate values are checked against a recomputation from all three masks. -/
def key0 : Binary73.F2E2.Key := ((92,[2,3,3,3,2,3,2],[2,1,2,0,0,0,1,0,1,0,0,0,0,0,1,0]),(0,[4,2,2,2,4,2,4],[6,1,0,1,1,2,0,1,0,1,1,2,1,2,0,1]),0)
def key1 : Binary73.F2E2.Key := ((92,[2,3,3,3,2,3,2],[2,1,2,0,0,0,1,0,1,0,0,0,0,0,1,0]),(0,[4,2,2,2,4,2,4],[6,1,0,1,1,2,0,1,0,1,1,2,1,2,0,1]),92)
def key2 : Binary73.F2E2.Key := ((116,[2,3,2,3,3,3,2],[2,1,2,0,1,0,0,0,0,0,1,0,0,0,1,0]),(0,[4,2,4,2,2,2,4],[6,1,0,1,0,1,1,2,1,2,0,1,1,2,0,1]),0)
def key3 : Binary73.F2E2.Key := ((116,[2,3,2,3,3,3,2],[2,1,2,0,1,0,0,0,0,0,1,0,0,0,1,0]),(0,[4,2,4,2,2,2,4],[6,1,0,1,0,1,1,2,1,2,0,1,1,2,0,1]),116)
def key4 : Binary73.F2E2.Key := ((212,[2,3,2,3,2,3,3],[2,1,2,0,0,0,1,0,0,0,1,0,1,0,0,0]),(0,[4,2,4,2,4,2,2],[6,1,0,1,1,2,0,1,1,2,0,1,0,1,1,2]),0)
def key5 : Binary73.F2E2.Key := ((212,[2,3,2,3,2,3,3],[2,1,2,0,0,0,1,0,0,0,1,0,1,0,0,0]),(0,[4,2,4,2,4,2,2],[6,1,0,1,1,2,0,1,1,2,0,1,0,1,1,2]),212)
def key6 : Binary73.F2E2.Key := ((252,[1,3,2,3,2,3,2],[2,0,2,1,0,0,1,0,0,0,1,0,0,0,1,0]),(0,[2,2,4,2,4,2,4],[6,1,0,1,0,1,1,2,0,1,1,2,0,1,1,2]),0)
def key7 : Binary73.F2E2.Key := ((252,[1,3,2,3,2,3,2],[2,0,2,1,0,0,1,0,0,0,1,0,0,0,1,0]),(0,[2,2,4,2,4,2,4],[6,1,0,1,0,1,1,2,0,1,1,2,0,1,1,2]),252)

def survivors : List Binary73.F2E2.Key := [key0,key1,key2,key3,key4,key5,key6,key7]

def checkTrial (r : Fin 8) (f : Binary73.F2E2.Line) (b c : Fin 256) (ns : Fin 7 → ℕ) : Bool :=
  match Binary73.F3EPairs93.decode ns (Binary73.F2E6.signsE r b) with
  | none => true
  | some ke => decide ((f,(b,List.ofFn ns,ke),c) ∈ survivors)

def checkKey (r : Fin 8) (f : Binary73.F2E2.Line) (nf : Fin 7 → ℕ) (b c : Fin 256) : Bool :=
  let ds := Binary73.F3T5.domainBits nf (Binary73.F3Outer93.maskAt f.1 b c)
  Binary73.F3T5.emptySlot ds || (Binary73.F3T5.eVectors ds).all (checkTrial r f b c)

def screen (r : Fin 8) (f : Binary73.F2E2.Line) : Bool :=
  match Binary73.F3OrdinaryPool93.decodeSeven f.2.1 with
  | none => false
  | some nf => Binary73.F3Outer93.masksBC.all fun b => Binary73.F3Outer93.masksBC.all (checkKey r f nf b)

def Checked (r : Fin 8) : Prop := ∀ f ∈ Binary73.F2E2.fList r, screen r f = true

set_option backward.isDefEq.respectTransparency true in
theorem trial_kept {r : Fin 8} {f : Binary73.F2E2.Line} {b c : Fin 256}
    {ns : Fin 7 → ℕ} {ke : List ℕ} (ok : checkTrial r f b c ns = true)
    (trial : Binary73.F3EPairs93.decode ns (Binary73.F2E6.signsE r b) = some ke) :
    (f,(b,List.ofFn ns,ke),c) ∈ survivors := by
  unfold checkTrial at ok
  rw [trial] at ok
  exact of_decide_eq_true ok

theorem kept {r : Fin 8} {f : Binary73.F2E2.Line} {b c : Fin 256} {nf ns : Fin 7 → ℕ}
    (ok : screen r f = true) (readF : Binary73.F3OrdinaryPool93.decodeSeven f.2.1 = some nf)
    (mb : b ∈ Binary73.F3Outer93.masksBC) (mc : c ∈ Binary73.F3Outer93.masksBC)
    (live : Binary73.F3T5.emptySlot (Binary73.F3T5.domainBits nf (Binary73.F3Outer93.maskAt f.1 b c)) ≠ true)
    (mem : ns ∈ Binary73.F3T5.eVectors (Binary73.F3T5.domainBits nf (Binary73.F3Outer93.maskAt f.1 b c))) :
    checkTrial r f b c ns = true := by
  have allB : (Binary73.F3Outer93.masksBC.all fun j => Binary73.F3Outer93.masksBC.all (checkKey r f nf j)) = true := by
    unfold screen at ok
    rw [readF] at ok
    exact ok
  have one := List.all_eq_true.mp (List.all_eq_true.mp allB b mb) c mc
  unfold checkKey at one
  have test := (Bool.or_eq_true_iff.mp one).resolve_left live
  exact List.all_eq_true.mp test ns mem

theorem listed {r : Fin 8} {a b c : Fin 256} {x : Binary73.F3Refine93.Rows} {picks : Binary73.F3Refine93.Picks}
    (data : Binary73.F2E6.Joint r a b c x picks) (ok : Checked r) :
    Binary73.F2E2.readKey a b c x ∈ survivors := by
  have pool (t : Fin 7) (ht : t ∈ Binary73.F3Refine93.ordinaryZ) : x t ∈ Binary73.F3OrdinaryPool93.poolsFor (Binary73.F3Outer93.maskAt a b c) t := by
    rw [Binary73.F3OrdinaryPool93.pool_at _ t ht]
    exact data.ordinaryRows t ht
  obtain ⟨live,mem⟩ := Binary73.F3T5.vector_kept x (Binary73.F3Outer93.maskAt a b c) picks data.columns pool data.bounded
  have pass := kept (f := Binary73.F2E2.packed a (x 0)) (nf := (x 0).counts) (ns := (x 1).counts)
    (ok _ data.first) (Binary73.F3OrdinaryPool93.decode_ofFn _) data.second data.third live mem
  exact trial_kept pass data.decoded

theorem assemble_groups {r : Fin 8} {fs : List (List Binary73.F2E2.Line)}
    (hf : Binary73.F2E2.fList r = fs.flatten) (good : ∀ chunk ∈ fs, chunk.all (screen r) = true) :
    Checked r := by
  intro f h
  rw [hf] at h
  obtain ⟨chunk,mem,inside⟩ := List.mem_flatten.mp h
  exact List.all_eq_true.mp (good chunk mem) f inside

#check Binary73.F1E7.key0
#check Binary73.F1E7.key1
#check Binary73.F1E7.key2
#check Binary73.F1E7.key3
#check Binary73.F1E7.key4
#check Binary73.F1E7.key5
#check Binary73.F1E7.key6
#check Binary73.F1E7.key7
#check Binary73.F1E7.survivors
#check Binary73.F1E7.checkTrial
#check Binary73.F1E7.checkKey
#check Binary73.F1E7.screen
#check Binary73.F1E7.Checked
#check Binary73.F1E7.trial_kept
#check Binary73.F1E7.kept
#check Binary73.F1E7.listed
#check Binary73.F1E7.assemble_groups

#print axioms Binary73.F1E7.key0
#print axioms Binary73.F1E7.key1
#print axioms Binary73.F1E7.key2
#print axioms Binary73.F1E7.key3
#print axioms Binary73.F1E7.key4
#print axioms Binary73.F1E7.key5
#print axioms Binary73.F1E7.key6
#print axioms Binary73.F1E7.key7
#print axioms Binary73.F1E7.survivors
#print axioms Binary73.F1E7.checkTrial
#print axioms Binary73.F1E7.checkKey
#print axioms Binary73.F1E7.screen
#print axioms Binary73.F1E7.Checked
#print axioms Binary73.F1E7.trial_kept
#print axioms Binary73.F1E7.kept
#print axioms Binary73.F1E7.listed
#print axioms Binary73.F1E7.assemble_groups

end Binary73.F1E7

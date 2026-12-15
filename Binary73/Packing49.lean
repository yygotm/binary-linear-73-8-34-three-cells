import Binary73.Transport49
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.BinaryRec
namespace Binary73.Boundary
open BinaryBasics Binary58 CodeArithmetic

/-- Encode a sorted or unsorted list of actual seven-bit labels one row at a time. -/
def maskOf (i : Nat) : List Nat → Nat
  | [] => 0
  | j::js => Nat.bit (j.testBit i) (maskOf i js)
theorem mask_bound (i : Nat) (js : List Nat) : maskOf i js < 2^js.length := by
  induction js with
  | nil => simp [maskOf]
  | cons j t ih => exact Nat.bit_lt_two_pow_succ_iff.mpr ih
theorem mask_bit (i : Nat) (js : List Nat) (j : Fin js.length) :
    (maskOf i js).testBit j.val = js[j.val].testBit i := by
  induction js with
  | nil => exact Fin.elim0 j
  | cons x t ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (ih k)

def packWords : List Nat → Nat
  | [] => 0
  | w::ws => w + radix * packWords ws
theorem at_packed {ws : List Nat} (hw : ∀ w ∈ ws, w < radix) (i : Fin ws.length) :
    blockAt (packWords ws) i.val = ws[i.val] := by
  induction ws with
  | nil => exact Fin.elim0 i
  | cons w t ih =>
    have h := hw w (by simp)
    refine Fin.cases ?_ (fun k => ?_) i
    · change (w + radix * packWords t) % radix = w
      simp [Nat.add_mod, Nat.mod_eq_of_lt h]
    · change blockAt ((w + radix * packWords t)/radix) k.val = t[k.val]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt h, Nat.zero_add]
      exact ih (fun z hz => hw z (by simp [hz])) k

def packLabels (js : List Nat) := packWords ((List.range 7).map fun i => maskOf i js)
theorem decoded_labels {js : List Nat} (h : js.length = 73) (j : Fin 73) :
    col (decoded (packLabels js)) j = bits (js[j.val]'(by omega)) := by
  let ws := (List.range 7).map fun i => maskOf i js
  have len : ws.length = 7 := by simp [ws]
  have hw (w) (hm : w ∈ ws) : w < radix := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
    simpa [radix,h] using mask_bound k js
  funext i
  have row := at_packed hw (i.cast len.symm)
  change blockAt (packWords ws) i.val = _ at row
  simp only [ws,List.getElem_map,List.getElem_range] at row
  change (if (blockAt (packWords ws) i.val).testBit j.val then (1:F) else 0) = _
  rw [row]
  have hb := mask_bit i.val js (j.cast h.symm)
  exact congrArg (fun t : Bool => if t then (1:F) else 0) hb
end Binary73.Boundary

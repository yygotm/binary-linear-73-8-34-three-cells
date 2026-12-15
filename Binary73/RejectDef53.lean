import Binary73.Bounds53
import Binary73.Entries53
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def entryRow (r : Nat) (i : Label) := digit (r >>> 56) 3 i.val
def kernelLabel (j : Fin 3) : Label := ⟨j.val+1,by omega⟩
def certByte (r : Nat) (j : Fin 3) (side : Bool) : Nat :=
  digit r 8 (1+2*j.val+(if side then 1 else 0))
def flipZ (w : Nat) := Fin.ofNat 2 (w/128)
def flipU (w : Nat) := Fin.ofNat 4 (w/32)
def xSide (w : Nat) := w.testBit 4
def ySide (w : Nat) := xor (xSide w) (decide (flipZ w=1))
def xLow (w : Nat) := Fin.ofNat 16 w
def yLow (w : Nat) : Label := xLow w ^^^ ⟨(flipU w).val,by have := (flipU w).isLt; omega⟩

def Conflict (q : BaseId) (r : Nat) (j : Fin 3) (side : Bool) : Prop :=
  let w := certByte r j side
  let x := sliceAddr (xSide w) (xLow w)
  let y := sliceAddr (ySide w) (yLow w)
  flips (kernelLabel j) side (flipZ w) (flipU w)=true ∧
  x≠origin ∧ y≠origin ∧ plusAddr x (lowAddr (flipZ w) (flipU w))=y ∧
  upperRoom q (entryRow r) (xSide w) (xLow w)+upperRoom q (entryRow r) (ySide w) (yLow w)<1024
instance (q r j side) : Decidable (Conflict q r j side) := by unfold Conflict; infer_instance
def RecOK (q : BaseId) (s : Label) (r : Nat) : Prop :=
  (∀ i,ke q s (tag r) i=entryRow r i) ∧ ∀ j side, Conflict q r j side
instance (q s r) : Decidable (RecOK q s r) := by unfold RecOK; infer_instance
def conflictsChecked (q : BaseId) := (List.finRange 16).all fun s =>
  (records q s).all fun r => decide (RecOK q s r)
end Binary73.Coincident52
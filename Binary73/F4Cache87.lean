import Binary73.F4Seeds86
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.BinaryRec

namespace Binary73.F4Cache87
open F4Columns75 F4TypeOptions78 F4Refine79 F4OrdinaryPool80
open Coincident52 (unionBits union_mem)

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/- Ordinary pool cache. Three bits per mask, separately in each of the
   seven columns. Only inclusion of every genuine row count is needed.
   Neither the row order nor the order of profile coordinates is changed. -/
def countCodes : List ℕ := [
  0xe040d80d88070d86036030d80d86036030d88070d80d8e040d86036030d86031900b06036030b01906030d86036030d80d86036030d86030b01906036031900b06030d86036030d88070d80d8e040d86036030d80d86036030d8e040d80d8807,
  0xc020d0098406090402402090090402402090405088050a020904024020906021900b04034010a81502020904024020900904024020904010a81502026021900b0403090402402090405088050a02090402402090090402402090c020d0098406,
  0xe030e01186070d86036030d80d86036030d86060980d0c030d86036030d86021980f04038030f81d86040d86036030d80d86036030d88030f81d86046021980f04030d86036030d86060980d0c030d86036030d80d86036030d8e030e0118607,
  0xc020900904050d0402402088098402402050406090090a020906024010904021900a84024020b01504020904032020900904016020904020a81904024021500b0402090202403090405090090c020884024020d0050402402098a02090090406,
  0xe030d80d86060e06036030981186036030d06070d80d8c030d86028030d86031980f86036030f01d86030d84036040d80d88036020d86030f81986036031d80f06030d86044030d86060d80d8e030986036030e00d0603603118c030d80d8607,
  0xc02090090405090602401090090401602090405090090c020d04024020884021900a84024020a81904020884024020d00984024020504020b01504024021500b0402050402402098406090090a02090403202090090202403090a02090090406,
  0xe030d80d86060d86028030d80d88036020d86060d80d8e030e06036030986031980f86036030f81986030986036030e01186036030d06030f01d86036031d80f06030d06036031186070d80d8c030d84036040d80d86044030d8c030d80d8607]

def alphabet : List (List ℕ) :=
  [[], [0], [1], [2], [3], [1,0], [2,1], [3,2]]

def permit (m : Fin 256) (i : Fin 7) : List ℕ :=
  let code := ((countCodes[i.val]?).getD 0 >>> (3 * m.val)) % 8
  (alphabet[code]?).getD []

def checkMask (m : Fin 256) : Bool :=
  (ordinaryPool m).all fun w =>
    (List.finRange 7).all fun i => decide (w.counts i ∈ permit m i)

def checkQuarter (j : ℕ) : Bool :=
  ((List.finRange 256).filter fun m => decide (m.val / 64 = j)).all checkMask

theorem quarter0 : checkQuarter 0 = true := by decide +kernel
theorem quarter1 : checkQuarter 1 = true := by decide +kernel
theorem quarter2 : checkQuarter 2 = true := by decide +kernel
theorem quarter3 : checkQuarter 3 = true := by decide +kernel

theorem count_included {m : Fin 256} {w : RowData} (hw : w ∈ ordinaryPool m)
    (i : Fin 7) : w.counts i ∈ permit m i := by
  have h : checkQuarter (m.val / 64) = true := by
    have limit := m.isLt
    have cases4 : m.val / 64 = 0 ∨ m.val / 64 = 1 ∨
        m.val / 64 = 2 ∨ m.val / 64 = 3 := by omega
    rcases cases4 with e | e | e | e
    · exact (congrArg checkQuarter e).trans quarter0
    · exact (congrArg checkQuarter e).trans quarter1
    · exact (congrArg checkQuarter e).trans quarter2
    · exact (congrArg checkQuarter e).trans quarter3
  unfold checkQuarter at h
  have ok := List.all_eq_true.mp h m
    (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true rfl⟩)
  unfold checkMask at ok
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok w hw)
    i (List.mem_finRange i))

/- Bit r indexes precisely occurrence r of the original typeOptions.
   In particular the same bit throughout the intersection means the
   same full profile, including its e coordinate. -/
def encode (t : Fin 7) (n : ℕ) : List (Fin 7 → ℕ) → ℕ
  | [] => 0
  | q :: qs => Nat.bit (decide (q t = n)) (encode t n qs)

theorem bit_get (t : Fin 7) (n : ℕ) (qs : List (Fin 7 → ℕ)) (r : Fin qs.length) :
    (encode t n qs).testBit r.val = decide (qs.get r t = n) := by
  induction qs with
  | nil => exact Fin.elim0 r
  | cons q qs ih =>
    refine Fin.cases ?_ (fun k => ?_) r
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (ih k)

def bits3 : List (List ℕ) := [
  [0x4200008502800000010a05402a,0x489521412a5548502a0254aa9555,0x93284a9650a812a554aca1502a80,0x240094280000250a815000000000,0x0],
  [0x9000000000130006026000c99,0x63604c0130006c31998d8633366,0x39c01b0c6c31b80ce607019cc000,0xc000e03380ce4000000000000000,0x0],
  [0x10482640000000000041330004c,0xa0a3519a0998209980028cc9a633,0x54582c014664d4664d3160065980,0xa000000b0030b0032c800000000,0x0],
  [0x8400086180010c387,0x3c00f7800f79e001ef3c78,0xffc3ff003ff00007fe000000,0xffff000000000000000000000000,0x0],
  [0x24000002500500000004a00a4052,0x932894012aa2e50052025545a92d,0x48954aa8855812aa2d490ab01680,0x4221540000085580b000000000,0x0],
  [0xc0000000000038000187000030e1,0x39c0e003800006cc6078d98c0f1e,0x6361b306cc601339e002673c000,0x904cc1339c000000000000000,0x0],
  [0xa002c1800000000000160d00034,0x545851a4b0680b0680028d269a4b,0xa0a382414693546934d412096580,0x10400020904a0904b2800000000,0x0]]

def bits4 : List (List ℕ) := [
  [0x40000000008400010a0000000000000000000008400010a0500000002140a80,0x4890021000912a428254a004200008502800000912a428254aa90a05404a9552a,0x29932a44a90b2650952ca15489521412a5548502b2650952ca150254aa95942a055,0x1224049942544801285000093284a9650a812a5544801285000004a1502a0000000,0x400012004a000000000000240094280000250a8000000000000000000000000000],
  [0x800000000000000000000900000000013000001200000000026000c04c0019,0x63000480000120000000063604c0130006c3180c6c098026000d863331b0c666,0x739c031b0260c6c098026039c01b0c6c31b80ce673803618d8637019cc0e033980,0x18c001ce00d873803618d86c000e03380ce4000018001c067019c80000000000000,0x2000060007018001c06701900000000000000000000000000000000000000000000],
  [0x10008241200000000000000000000000000000020904c8000000000008266000,0xa0a5051a8c020904c80000104826400000000014146a33413304133000519934c,0x34545aa2c1614146a334133a0a3519a0998209980a8b058028cc9a8cc9a62c00cb3,0xa0a00500000a8b058028cc54582c014664d4664c14000001600616006590000000,0x10000000000140000016000a000000b0030b003200000000000000000000000000],
  [0x100000000000840008600000000001080010c30002187,0x7801e0000003c00f7800f780000007801ef001ef3c003de78,0x7fe0001ff87fe00000ffc3ff003ff0000001ff87fe007fe0000ffc0000,0x7fff801fffe0000000ffff00000000000001fffe0000000000000000000000,0x3ffff80000000000000000000000000000000000000000000000000000000000000],
  [0x4000000000048000004a0000000000000000000048000004a00a00000009401480,0x12240120000126512802554240000025005000001265128025545ca00a404aa8b52,0x29932c9944a0912a95510ab932894012aa2e50052912a95510ab025545a9215602d,0x489244aa54008442a800048954aa8855812aa2c008442a8000010ab0160000000,0x4002110a0000000000000422154000008558000000000000000000000000000],
  [0x20000000000000000000000c000000000003800018000000000007000030e000061,0x18c0060000018000000000039c0e003800006cc607381c00700000d98c0f1b3181e,0x739c1ce07007381c00700006361b306cc601339e0c6c3660d98c02673c004ce780,0x63031b0d80c6c3660d98000904cc1339c0000000120998267380000000000000,0x80048260012099826700000000000000000000000000000000000000000000],
  [0x100005001600000000000000000000000000000014005830000000000002c1a000,0xa0a02a2c28c140058300000a002c180000000000a8b0a34960d0160d00051a4d34,0x34545d051c12a8b0a34960d545851a4b0680b0681414704828d26a8d269a82412cb,0xa0a0082001414704828d2a0a38241469354693402080004120941209650000000,0x10000000002080004120010400020904a0904a00000000000000000000000000]]

def cached (m : ℕ) (t : Fin 7) (n : ℕ) : ℕ :=
  let book := if m = 3 then bits3 else bits4
  (((book[t.val]?).getD [])[n]?).getD 0

theorem bits_three : ∀ t : Fin 7, ∀ n : Fin 5,
    cached 3 t n.val = encode t n.val (typeOptions 3) := by decide +kernel

theorem bits_four : ∀ t : Fin 7, ∀ n : Fin 5,
    cached 4 t n.val = encode t n.val (typeOptions 4) := by decide +kernel

/-- Out-of-cache counts use the original definition, never a default zero. -/
def bucket (i t : Fin 7) (n : ℕ) : ℕ :=
  if n < 5 then cached (smallSize i) t n else encode t n (typeOptions (smallSize i))

theorem bucket_eq (i t : Fin 7) (n : ℕ) :
    bucket i t n = encode t n (typeOptions (smallSize i)) := by
  unfold bucket
  by_cases h : n < 5
  · rw [if_pos h]
    have sizes : smallSize i = 3 ∨ smallSize i = 4 := by
      unfold smallSize
      split <;> simp
    rcases sizes with e | e
    · rw [e]; exact bits_three t ⟨n,h⟩
    · rw [e]; exact bits_four t ⟨n,h⟩
  · rw [if_neg h]

theorem bucket_hit (i t : Fin 7) (n : ℕ) (r : Slot i)
    (e : (typeOptions (smallSize i)).get r t = n) :
    (bucket i t n).testBit r.val = true := by
  rw [bucket_eq, bit_get]
  exact decide_eq_true e

def dirBits (i t : Fin 7) (m : Fin 256) : ℕ :=
  unionBits ((permit m i).map (bucket i t))

theorem dir_hit (i t : Fin 7) (m : Fin 256) (r : Slot i)
    {w : RowData} (hw : w ∈ ordinaryPool m)
    (e : (typeOptions (smallSize i)).get r t = w.counts i) :
    (dirBits i t m).testBit r.val = true := by
  exact union_mem ((permit m i).map (bucket i t)) (bucket i t (w.counts i)) r.val
    (List.mem_map.mpr ⟨w.counts i,count_included hw i,rfl⟩) (bucket_hit i t _ r e)

#check quarter0
#check quarter1
#check quarter2
#check quarter3
#check count_included
#check bit_get
#check bits_three
#check bits_four
#check bucket_eq
#check bucket_hit
#check dir_hit
#print axioms quarter0
#print axioms quarter1
#print axioms quarter2
#print axioms quarter3
#print axioms count_included
#print axioms bit_get
#print axioms bits_three
#print axioms bits_four
#print axioms bucket_eq
#print axioms bucket_hit
#print axioms dir_hit

end Binary73.F4Cache87

import Binary73.Valid53
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

abbrev Oid := Fin 60
def digit (n b i : Nat) := (n >>> (b*i)) % 2^b
def omask (o : Oid) : Mask := Fin.ofNat 256 (digit 0xfcf0f0f0f0f0f0f0f0e8e4d8d4ccccccccccccccccc0b8b4aca09c90888478746c605c5048443c3c3c3c3c3c3c3c30282418140c0000000000000000 8 o.val)
def oval (o : Oid) (j : Label) : Nat := digit
  0x8008008001240010000000009010000000000250000000000019000000000010240000000010009000000010000240000010000009040008008200000048208000000208048000200008008040240000010000009000010000000240010000000009010000000000250000000000019000000000010240000000010009001008008008008008040200208048000000008040008200000048000208208000048000200008040008000000048208200040008008048208000000008008200040048000208000040008200008008200008040000208000048040200008008000000208048250000000000019000000000010240000000010009000000010000240000010000009000010000000240010000000009008008001008048000000208008040200008008200040008208000000048008001008008240000000010009000000010000240000010000009000010000000240010000000009010000000000250000000000019 3 (16*o.val+j.val)
def onum (o : Oid) (i : Fin 7) : Nat := digit
  0x45145928329121168209220869a04b28845164929245169928a29045148228a2514512ca09144868324a21145a09208868864a44a45a45a28a2d125148a08a45125228a49145048a2ca4524522ca29141148928a45141228b29144948a2924594522922924104d10436502522422d925048a24348925348a2d145169228a65145328a29245148a28b49965348a2d965248a2d36526522d22d24924d34d3 3 (7*o.val+i.val)
def selectOrd (m : Index) (s : Fin 9) : Oid := Fin.ofNat 60 (digit
  0xec0000000000000eb9e37db5d33c80000000000031000000000000c0000000000002f00000000000002eb6caeaa689e60000000000009400000000000240000000000008c00000000000220000000000008400000000000200000000000007c000000000001e00000000000074000000000001c0000000000006c000000000001a0000000000006400000000000180000000000005c000000000001600000000000001551349140f38d00000000000030000000000000b0000000000002800000000000090000000000002000000000000001c61440c2040 6 (9*m.val+s.val))
def osize (l : Fin 7) := if l.val%2=0 then 4 else 3
theorem size_eq : ∀ l : Fin 7,cardinal (label7 l)=osize l := by decide +kernel
def Reads (m : Index) (s : Fin 9) : Prop :=
  let k := ordinaryAt (expand m) s
  let o := selectOrd m s
  (∑ u,k u)=4 → omask o=expand m ∧ k=oval o
instance (m : Index) (s : Fin 9) : Decidable (Reads m s) := by unfold Reads; infer_instance
theorem select_sound : ∀ m s,Reads m s := by decide +kernel
theorem counts_sound : ∀ (o : Oid) (l : Fin 7),
    spectral 1 (oval o) (label7 l)=16*((osize l:ℤ)-2*onum o l) := by decide +kernel

theorem ordinary_id {A B G : Mask} {k : Fin 8 → Label → Nat} {tau : Fin 8 → ℤ}
    (pr : LocalProfile A B G k tau) (v : validMask A ∧ validMask B ∧ validMask G)
    (z : Fin 8) (hz : 2≤z.val) : ∃ o : Oid, omask o=masksAt A B G z ∧ k z=oval o := by
  have ok : validMask (masksAt A B G z) := by
    have a := v.1; have b := v.2.1; have g := v.2.2
    fin_cases z <;> first | contradiction | exact b | exact valid_xor _ _ a b | exact g |
      exact valid_xor _ _ a g | exact valid_xor _ _ b g | exact valid_xor _ _ (valid_xor _ _ a b) g
  obtain ⟨s,eq,h⟩ := pr.slots z hz
  let m := compress (masksAt A B G z)
  have em : expand m=masksAt A B G z := compress_expand _ ok
  have kEq : k z=ordinaryAt (expand m) s := by rw [em,eq]
  obtain ⟨mask,vals⟩ := select_sound m s (kEq ▸ h)
  exact ⟨_,mask.trans em,kEq.trans vals⟩

#print axioms ordinary_id
end Binary73.Coincident52
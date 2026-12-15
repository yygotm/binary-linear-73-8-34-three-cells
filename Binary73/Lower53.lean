import Binary73.PairBand053
import Binary73.PairBand153
import Binary73.PairBand253
import Binary73.PairBand353
import Binary73.PairBand453
import Binary73.PairBand553
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
theorem pair_bound (a b : Oid) : PairProof a b := by
  fin_cases a
  · exact boundOrd0 b
  · exact boundOrd1 b
  · exact boundOrd2 b
  · exact boundOrd3 b
  · exact boundOrd4 b
  · exact boundOrd5 b
  · exact boundOrd6 b
  · exact boundOrd7 b
  · exact boundOrd8 b
  · exact boundOrd9 b
  · exact boundOrd10 b
  · exact boundOrd11 b
  · exact boundOrd12 b
  · exact boundOrd13 b
  · exact boundOrd14 b
  · exact boundOrd15 b
  · exact boundOrd16 b
  · exact boundOrd17 b
  · exact boundOrd18 b
  · exact boundOrd19 b
  · exact boundOrd20 b
  · exact boundOrd21 b
  · exact boundOrd22 b
  · exact boundOrd23 b
  · exact boundOrd24 b
  · exact boundOrd25 b
  · exact boundOrd26 b
  · exact boundOrd27 b
  · exact boundOrd28 b
  · exact boundOrd29 b
  · exact boundOrd30 b
  · exact boundOrd31 b
  · exact boundOrd32 b
  · exact boundOrd33 b
  · exact boundOrd34 b
  · exact boundOrd35 b
  · exact boundOrd36 b
  · exact boundOrd37 b
  · exact boundOrd38 b
  · exact boundOrd39 b
  · exact boundOrd40 b
  · exact boundOrd41 b
  · exact boundOrd42 b
  · exact boundOrd43 b
  · exact boundOrd44 b
  · exact boundOrd45 b
  · exact boundOrd46 b
  · exact boundOrd47 b
  · exact boundOrd48 b
  · exact boundOrd49 b
  · exact boundOrd50 b
  · exact boundOrd51 b
  · exact boundOrd52 b
  · exact boundOrd53 b
  · exact boundOrd54 b
  · exact boundOrd55 b
  · exact boundOrd56 b
  · exact boundOrd57 b
  · exact boundOrd58 b
  · exact boundOrd59 b

theorem same_base {q : BaseId} {a b : Oid} {n : Fin 7 → Nat}
    (ma : baseA q=pairMask a b) (co : ∀ l,n l%4=baseN q l)
    (ts : ∀ l,Tri (osize l) (onum a l) (onum b l) (n l)) : pairBase a b=q := by
  have self := (by decide +kernel : ∀ q : BaseId,
    Fin.ofNat 60 (digit 0xefa000000e78000000000000000000000000df6000000d74033cb1c2fb80b40b0002b02a0290289c09809409238a102001f00000078000000000000000000000000074000000001c01b0000006800000196000000005c001600054000000001401300000048000000000000000000000000044000000001000f00000038000d0000003002c000000000a240000000008007000000180000000000000000000000000140000000004003000000080000000000000000000000000040000000000 6
      (sigIndex (baseA q) (baseN q 0) (baseN q 1) (baseN q 3))) = q) q
  have parity (l : Fin 7) : (onum a l+onum b l)%2=baseN q l%2 := by
    have ⟨_,_,_,_,h⟩ := ts l; have v := co l; omega
  unfold pairBase idxPair sigIndex; rw [←ma,parity,parity,parity]; exact self

theorem actual_pair {q : BaseId} {a b : Oid} {n : Fin 7 → Nat}
    (ma : baseA q=pairMask a b) (co : ∀ l,n l%4=baseN q l)
    (le : ∀ l,n l≤osize l) (ts : ∀ l,Tri (osize l) (onum a l) (onum b l) (n l)) (i : Label) :
    lv q false i≤cv (ov a) (ov a) i+cv (ov b) (ov b) i ∧
    lv q true i≤cv (ov a) (ov b) i ∧ lv q true i≤cv (ov b) (ov a) i := by
  have eq := same_base ma co ts
  have ok : pairAllows q a b=true := by
    apply List.all_eq_true.mpr; intro l _; apply List.any_eq_true.mpr
    have m := (by decide : ∀ l : Fin 7,osize l<5) l
    exact ⟨n l,List.mem_range.mpr (lt_of_le_of_lt (le l) m),decide_eq_true ⟨le l,co l,ts l⟩⟩
  have chk := pair_bound a b
  unfold PairProof at chk; rw [eq] at chk
  exact chk ma ok i

#print axioms actual_pair
end Binary73.Coincident52
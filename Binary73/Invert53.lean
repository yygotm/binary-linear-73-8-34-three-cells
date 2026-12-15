import Binary73.Base53
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

def nAt (q : BaseId) (sel : Label) (l : Fin 7) := if baseN q l=0 ∧ l.val%2=0 ∧ sel.val.testBit (l.val/2) then 4 else baseN q l
def Canonical (q : BaseId) (sel : Label) : Prop :=
  ∀ i : Fin 4,sel.val.testBit i.val=true → baseN q ⟨2*i.val,by omega⟩=0
instance (q : BaseId) (s : Label) : Decidable (Canonical q s) := by unfold Canonical; infer_instance

theorem n_coverage {q : BaseId} {n : Fin 7 → Nat} (h : ∀ l,n l%4=baseN q l)
    (le : ∀ l,n l≤osize l) : ∃ sel,Canonical q sel ∧ ∀ l,n l=nAt q sel l := by
  let flags : Word 4 := fun i => if n ⟨2*i.val,by omega⟩=4 then 1 else 0
  let sel := Example50.enumSmall.symm flags
  have flag (i : Fin 4) : sel.val.testBit i.val=true ↔ n ⟨2*i.val,by omega⟩=4 := by
    have eq := congrFun (Example50.enumSmall.apply_symm_apply flags) i
    change (if sel.val.testBit i.val then (1:F) else 0)=(if n ⟨2*i.val,by omega⟩=4 then 1 else 0) at eq
    split_ifs at eq <;> simp_all
  refine ⟨sel,fun i hi => ?_,fun l => ?_⟩
  · rw [←h,(flag i).mp hi]
  · have hh := h l; have ub := le l
    let i : Fin 4 := ⟨l.val/2,by omega⟩
    unfold osize at ub
    by_cases even : l.val%2=0
    · have li : (⟨2*i.val,by omega⟩:Fin 7)=l := Fin.ext (by dsimp [i]; omega)
      have f := flag i; rw [li] at f
      unfold nAt; change n l=(if baseN q l=0 ∧ l.val%2=0 ∧ sel.val.testBit i.val then 4 else _)
      by_cases four : n l=4
      · rw [if_pos ⟨by omega,even,f.mpr four⟩,four]
      · rw [if_neg (fun t => four (f.mp t.2.2))]; simp only [even,if_pos] at ub; omega
    · simp [nAt,even]; simp [even] at ub; omega

def pSum (k : Label → Nat) (x : Fin 8) : ℤ := k (evenIndex x)+(k (oddIndex x):ℤ)
theorem sum_pairs (f : Label → ℤ) : (∑ i,f i)=∑ x : Fin 8,(f (evenIndex x)+f (oddIndex x)) := by
  simp only [Fin.sum_univ_succ,evenIndex,oddIndex]; abel

theorem even_spectral (k : Label → Nat) (l : Fin 7) :
    spectral 0 k (label7 l)=spectral 0 (fun _ => 0) (label7 l)-8*transform (pSum k) l.succ := by
  have sg := (by decide +kernel : ∀ (l : Fin 7) (x : Fin 8),
    sign (bit (label7 l) (evenIndex x))=chi l.succ x ∧
    sign (bit (label7 l) (oddIndex x))=chi l.succ x) l
  unfold spectral hat
  rw [sum_pairs,sum_pairs (fun j => (73-2*fullRow 0 (fun _=>0) j)*sign (bit (label7 l) j))]
  unfold transform
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  simp only [(sg x).1,(sg x).2,fullRow,pSum,Nat.cast_zero]
  ring

def coeff (n : Fin 7 → Nat) (i : Fin 8) : ℤ :=
  if h : i.val=0 then 24 else
    let l : Fin 7 := ⟨i.val-1,by omega⟩
    (-2)*((osize l:ℤ)-2*n l) - (if l.val%2=1 then 2 else 0)
def sumNum (n : Fin 7 → Nat) (x : Fin 8) := ∑ i,chi i x*coeff n i

theorem sums_recovered {A B G : Mask} {k tau n} (pr : LocalProfile A B G k tau) (cs : Counts k n)
    (x : Fin 8) : sumNum (fun l => n l 1) x=8*pSum (k 1) x := by
  have tr (i : Fin 8) : transform (pSum (k 1)) i=coeff (fun l => n l 1) i := by
    refine Fin.cases ?_ (fun l => ?_) i
    · have ones := (by decide : ∀ x : Fin 8,chi 0 x=1)
      have eq := sum_pairs (fun u => (k 1 u:ℤ))
      have hmass : (∑ u,(k 1 u:ℤ))=24 := by exact_mod_cast pr.eMass
      simp only [transform,ones,one_mul]; change _=(24:ℤ)
      exact eq.symm.trans hmass
    · have eq := even_spectral (k 1) l
      have sp := cs.spec l 1 (by decide)
      have num := (by decide +kernel : ∀ l : Fin 7,
        spectral 0 (fun _=>0) (label7 l)=(if l.val%2=1 then -16 else 0)) l
      change spectral 0 (k 1) (label7 l)=16*((osize l:ℤ)-2*n l 1) at sp
      rw [sp,num] at eq
      have co : coeff (fun l => n l 1) l.succ= -2*((osize l:ℤ)-2*n l 1)-(if l.val%2=1 then 2 else 0) := by simp [coeff,Fin.val_succ]
      rw [co]; split_ifs at * <;> omega
  simpa only [sumNum,←tr] using inverse (pSum (k 1)) x

def walTable : Array Nat := #[0x44404444555155553531353546424646335133554462446624422446355335575331533564426446442244265533553742424246535353573333333744444448,
0x55513333666244444642242457533535446222445573335535531335466424466442422475535335553333156644442653533135646442464444222655553337,
0x35315353464264642622444437335555244242643553537515333355264444664422624455337355351353354624644633335155444462662424424635355357,
0x46424242575353533733333348444444355331534664426426442244375533555533513366446244462442245735533544444044555551553535313546464246,
0x33515533446266442442462435535735226244443373555513533535246446464242642453537535333355154444662631535335426464462244442633555537,
0x44624422557355333553351346644624337333334484444424642424357535355353531364646424444444045555551542644224537553353355331544664426,
0x24426442355375531533553326446644135353532464646404444444155555553333733344448444242464243535753522446244335573551335533524466446,
0x35535331466464422644442237555533246442423575535315553333266644444444622255557333353553134646642433555133446662442446422435575335,
0x53313553644246644422264455333755424224645353357533331555444426666222444473335555531335356424464651333355624444664224244653353557,
0x64422442755335535533153366442644535313536464246444440444555515557333333384444444642424247535353562442244735533555335133564462446,
0x44224462553355733513355346244664333333734444448424242464353535755313535364246464440444445515555542244264533553753315335544264466,
0x55333351664444624624244257353553444422625555337335351353464624646424424275355353551533336626444453353153644642644426224455373355,
0x42424642535357533333373344444844315335534264466422442644335537555133553362446644422446245335573540444444515555553135353542464646,
0x53533531646446424444262255553733426424425375355333551533446626446244442273555533533535136446462451553333626644444246242453573535,
0x33335551444466622424464235355753224444623355557313353553244646644224644253357553331555334426664431355353424664642226444433375555,
0x44444440555555513535353146464642335533514466446224462442355735535335533164466442442644225537553342464242535753533337333344484444]
def fw (m : Mask) (x : Fin 8) : ℤ :=
  2*(digit walTable[m.val/16]! 4 (8*(m.val%16)+x.val):ℤ)-8
theorem fast_wal : ∀ m x,wal m x=fw m x := by decide +kernel

theorem diff_recovered {A B G : Mask} {k tau} (pr : LocalProfile A B G k tau) :
    ∃ v : Mask,∀ x,4*difference (k 1) x=4*fw v x-fw A x := by
  classical
  let f : Word 8 := fun t => if tau t=0 then (bits A.val : Word 8) t else (bits A.val : Word 8) t + 1
  let v := cube.symm f
  have ev (i : Fin 8) : (bits v.val : Word 8) i=f i := congrFun (cube.apply_symm_apply f) i
  refine ⟨v,fun x => ?_⟩
  rw [pr.eDiff,←fast_wal,←fast_wal]
  unfold wal
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _
  rw [ev]; unfold f
  rcases pr.binaryTau t with h|h
  · simp [h]; ring
  · simp only [h,show ¬(1:ℤ)=0 by decide,ite_false]
    rw [show sign ((bits A.val : Word 8) t+1)= -sign ((bits A.val : Word 8) t) from
      (by decide : ∀ x : F,sign (x+1)= -sign x) _]; ring

#print axioms sums_recovered
#print axioms diff_recovered
end Binary73.Coincident52
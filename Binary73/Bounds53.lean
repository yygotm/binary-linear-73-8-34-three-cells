import Binary73.Lower53
namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def uv (i : Label) : ℤ := if i=0 then 0 else (wtLabel i:ℤ)-34
def ev (k : Label → Nat) (i : Label) : ℤ := (if i.val<4 then 2 else 0)+4*(k i:ℤ)
def sliceAddr (b : Bool) (u : Label) : Addr := (if b then 1 else 0,u)
def directWeight (k : Label → Nat) (b : Bool) (i : Label) : ℤ :=
  if b then 34+ev k i else wtLabel i
def upperRoom (q : BaseId) (k : Label → Nat) (b : Bool) (i : Label) : ℤ :=
  let left := if b then cv uv (ev k) i+cv (ev k) uv i + 6*lv q true i
              else cv uv uv i+cv (ev k) (ev k) i + 3*lv q false i
  3960-60*directWeight k b i-left

theorem uv_read (k : Fin 8 → Label → Nat) : (fun i => rowValue k (0,i))=uv := by
  funext i; by_cases eq : i=0 <;> simp [rowValue,rowWeight,origin,uv,eq]

theorem ev_read (k : Fin 8 → Label → Nat) : (fun i => rowValue k (1,i))=ev (k 1) := by
  funext i
  have eq := (by decide +kernel : ∀ j : Label,2*alpha 0 0 j=(if j.val<4 then 2 else 0 : ℤ)) i
  simp [rowValue,rowWeight,origin,fullRow,ev,eq]; omega

theorem ord_read {k : Fin 8 → Label → Nat} {z : Fin 8} {o : Oid} (hz : 2≤z.val) (eq : k z=oval o) :
    (fun i => rowValue k (z,i))=ov o := by
  have z0 : z≠0 := by intro a; subst z; contradiction
  have z1 : z≠1 := by intro a; subst z; contradiction
  funext i
  have h := (by decide +kernel : ∀ j : Label,2*alpha 1 0 j=(if j.val<4 then 0 else 2 : ℤ)) i
  simp [rowValue,rowWeight,fullRow,origin,eq,z0,z1,h,ov]; omega

def EightSum (f : Fin 8 → ℤ) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7
theorem eight_sum (f : Fin 8 → ℤ) : (∑ t,f t)=EightSum f := by simp [EightSum,Fin.sum_univ_succ]; abel

theorem decomposeCorr (k : Fin 8 → Label → Nat) (z : Fin 8) (i : Label) :
    rowCorr k (z,i) = EightSum (fun t => cv (fun j => rowValue k (t,j))
                                     (fun j => rowValue k (t^^^z,j)) i) := by
  rw [rowCorr,Fintype.sum_prod_type,←eight_sum]; rfl

def pairBounds (q : BaseId) (k : Fin 8 → Label → Nat) (z w : Fin 8) (i : Label) : Prop :=
  let v := fun t j => rowValue k (t,j)
  lv q false i≤cv (v z) (v z) i+cv (v w) (v w) i ∧
  lv q true i≤cv (v z) (v w) i ∧ lv q true i≤cv (v w) (v z) i

theorem pair_masks (A B G : Mask) :
    (masksAt A B G 2 ^^^ masksAt A B G 3)=A ∧ (masksAt A B G 4 ^^^ masksAt A B G 5)=A ∧
    (masksAt A B G 6 ^^^ masksAt A B G 7)=A := by
  change B^^^(A^^^B)=A ∧ G^^^(A^^^G)=A ∧ (B^^^G)^^^(A^^^B^^^G)=A
  refine ⟨?_,?_,?_⟩ <;> apply cube.injective <;> simp only [cube_xor] <;> funext i
  · exact (by decide : ∀ a b : F,b+(a+b)=a) _ _
  · exact (by decide : ∀ a b : F,b+(a+b)=a) _ _
  · exact (by decide : ∀ a b g : F,(b+g)+(a+b+g)=a) _ _ _

theorem physical_upper {A B G : Mask} {k tau n} (pr : LocalProfile A B G k tau)
    (v : validMask A ∧ validMask B ∧ validMask G) (cs : Counts k n) (q : BaseId)
    (qa : baseA q=A) (co : ∀ l,n l 1%4=baseN q l) (b : Bool) (i : Label) :
    room k (sliceAddr b i)≤upperRoom q (k 1) b i := by
  have pair (z w : Fin 8) (hz : 2≤z.val) (hw : 2≤w.val)
      (eq : z^^^w=1) (m : masksAt A B G z^^^masksAt A B G w=A) : pairBounds q k z w i := by
    obtain ⟨o,om,ok,on'⟩ := ordinary_count_id pr v cs z hz
    obtain ⟨p,pm,pk,pn⟩ := ordinary_count_id pr v cs w hw
    have ts (l : Fin 7) : Tri (osize l) (onum o l) (onum p l) (n l 1) := by
      have h := cs.triangle l z w; simpa only [eq,on',pn] using h
    have h := actual_pair (q:=q) (a:=o) (b:=p) (n:=fun l => n l 1)
      (by rw [pairMask,om,pm,m,qa]) co (fun l => cs.leSize l 1) ts i
    unfold pairBounds; simpa only [ord_read hz ok,ord_read hw pk] using h
  obtain ⟨m1,m2,m3⟩ := pair_masks A B G
  have b1 := pair 2 3 (by decide) (by decide) (by decide) m1
  have b2 := pair 4 5 (by decide) (by decide) (by decide) m2
  have b3 := pair 6 7 (by decide) (by decide) (by decide) m3
  dsimp only [pairBounds] at b1 b2 b3
  cases b
  · change 3960-60*rowWeight k (0,i)-rowCorr k (0,i)≤_
    rw [decomposeCorr]; unfold EightSum
    simp only [(by decide : ∀ a : Fin 8,a^^^0=a),uv_read,ev_read]
    change 3960-60*(wtLabel i:ℤ)-_≤3960-60*(wtLabel i:ℤ)-_
    simp only [Bool.false_eq_true,ite_false]
    omega
  · change 3960-60*rowWeight k (1,i)-rowCorr k (1,i)≤_
    rw [decomposeCorr]; unfold EightSum
    simp only [show (0:Fin 8)^^^1=1 by decide,show (1:Fin 8)^^^1=0 by decide,show (2:Fin 8)^^^1=3 by decide,show (3:Fin 8)^^^1=2 by decide,show (4:Fin 8)^^^1=5 by decide,show (5:Fin 8)^^^1=4 by decide,show (6:Fin 8)^^^1=7 by decide,show (7:Fin 8)^^^1=6 by decide,uv_read,ev_read]
    have wt : rowWeight k (1,i)=34+ev (k 1) i := by
      have h := congrFun (ev_read k) i
      change (if (1,i)=origin then 0 else rowWeight k (1,i)-34)=ev (k 1) i at h
      rw [if_neg (by intro eq; exact (by decide : (1:Fin 8)≠0) (congrArg Prod.fst eq))] at h; omega
    rw [wt]; unfold upperRoom directWeight; simp only [ite_true]; omega

#print axioms physical_upper
end Binary73.Coincident52
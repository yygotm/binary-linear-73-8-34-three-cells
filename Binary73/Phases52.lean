import Binary73.Coincident51
import Binary73.Unique51

namespace Binary73.Coincident52
open BinaryBasics Binary58 CodeArithmetic Leaf50 FZero Trunk51
open scoped Classical BigOperators
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U Q : Submodule F C} {e : Q}

-- The parity of a quintet is its extra point in D*. This definition makes sense
-- even if two physical coordinates restrict to the same functional on D.
def point (s : Sites) : Module.Dual F Q := ∑ j : Fin 5, (atU (U:=Q) (s j))

theorem point_apply (s : Sites) (z : Q) : point s z = ∑ j, values s z j := by
  simp only [point, LinearMap.sum_apply]; rfl

theorem quintet_parity : ∀ v : Word 5, let b := sign (∑ j,v j)
    ((∑ j,sign (v j))=1 ∨ (∑ j,sign (v j))= -1 → (∑ j,sign (v j))=b) ∧
    ((∑ j,sign (v j))=3 ∨ (∑ j,sign (v j))= -3 → (∑ j,sign (v j))= -3*b) ∧
    ((∑ j,sign (v j))=5 ∨ (∑ j,sign (v j))= -5 → (∑ j,sign (v j))=5*b) := by
  decide +kernel

def gauge (a b : F) : Label := if a=0 then (if b=0 then 0 else 2) else (if b=0 then 3 else 1)
def shift (s : Fin 8 → Sites) (z : Q) := gauge (point (s 0) z) (point (s 1) z)
def alt (i : Fin 8) : F := if i.val%2=0 then 0 else 1
def phase (s : Fin 8 → Sites) (i : Fin 8) : Module.Dual F Q :=
  point (s i) + point (s 0) + alt i • (point (s 0) + point (s 1))

theorem gauge_eval : ∀ (i : Fin 8) (a b : F),
    bit (oddLabel i) (gauge a b)=a + alt i*(a+b) := by decide +kernel

theorem phase_sign (s : Fin 8 → Sites) (i : Fin 8) (z : Q) :
    sign ((phase s i) z)=sign (bit (oddLabel i) (shift s z))*sign (point (s i) z) := by
  simp only [phase,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,shift,gauge_eval,←sign_add]
  congr 1; abel

theorem normalized (s : Fin 8 → Sites) : phase (Q:=Q) s 0=0 ∧ phase (Q:=Q) s 1=0 := by
  constructor <;> ext z <;>
    simp only [phase,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,
      show alt 0=0 by decide,show alt 1=1 by decide,zero_mul,one_mul,add_zero] <;>
    first | exact (by decide : ∀ a : F,a+a=0) _ | exact (by decide : ∀ a b : F,b+a+(a+b)=0) _ _

def row (ch : Chart C U) (s : Fin 8 → Sites) (z : Q) (j : Label) :=
  mult ch z.val (j^^^shift s z)

def normalFactor (s : Sites) (z : Q) : ℤ := if normal s z then 5 else -3

structure OddData (ch : Chart C U) (e : Q) (s : Fin 8 → Sites) : Prop where
  blocks : ∀ i,Finset.univ.map (s i)=block (odd ch.a i)
  origin : phase (Q:=Q) s 0=0 ∧ phase (Q:=Q) s 1=0
  exceptionalMass : (∑ j,row ch s e j)=24
  ordinaryMass : ∀ z∈D U Q,z≠0 → z≠e → (∑ j,row ch s z j)=4
  exceptional : ∀ i, transform (difference (row ch s e)) i =
    -2*normalFactor (s i) e*sign (phase s i e)
  ordinary : ∀ z∈D U Q,z≠0 → z≠e → ∀ i,transform (difference (row ch s z)) i =
    -2*sign (phase s i z)

theorem shift_hat (ch : Chart C U) (s : Fin 8 → Sites) (z : Q) (i : Fin 8) :
    transform (difference (row ch s z)) i =
    sign (bit (oddLabel i) (shift s z))*hat (mass ch z.val) (oddLabel i) := by
  rw [←odd_transform]
  exact hat_shift (mass ch z.val) (shift s z) (oddLabel i)

theorem shift_mass (ch : Chart C U) (s : Fin 8 → Sites) (z : Q) :
    (∑ j,row ch s z j)=∑ j,mult ch z.val j :=
  (xorShift (shift s z)).sum_comp (mult ch z.val)

theorem physical_odd_data (cell : Intrinsic.Cell C U 34) (h : Coincident U Q e) (ch : Chart C U) :
    ∃ s : Fin 8 → Sites, OddData ch e s := by
  obtain ⟨s,bs,total,_⟩ := coincident_row cell h ch
  have p := (cell_iff.mp cell).1
  have qe := (qzero p e.val).mpr ((h.zeros e h.mem).mpr (Or.inr rfl))
  have qo (z : Q) (zd : z∈D U Q) (nz : z≠0) (ne : z≠e) : qbit z.val.val=1 :=
    (by decide : ∀ x : F,x≠0 → x=1) _ (fun eq =>
      ((h.zeros z zd).mp ((qzero p z.val).mp eq)).elim nz ne)
  have eqs (z : Q) (zd : z∈D U Q) (nz : z≠0) (i : Fin 8) := row_equations p ch h.comp z nz 0
    (orthogonal_phase p ch z.val (h.aligned z zd)) _ (oddLabel i) (odd_reads_label ch i)
      ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  have az (i : Fin 8) := alpha_zero _ ((odd_reads_label ch i 1).symm.trans (odd_one ch i))
  refine ⟨s,bs,normalized s,(shift_mass ..).trans total,?_,?_,?_⟩
  · intro z zd nz ne
    have t := (eqs z zd nz 0).1
    rw [qo z zd nz ne,(az 0).2.1,ordinary_outer p ch h.comp e h.eight z nz ne] at t
    rw [shift_mass]
    have tt : (∑ i,(mult ch z.val i:ℤ))=4 := by change (∑ i,mass ch z.val i)=4; omega
    exact_mod_cast tt
  · intro i
    have eq := (eqs e h.mem h.ne_zero i).2
    rw [qe,(az i).2.2.1,block_sum_sites _ _ (bs i) e] at eq
    rw [shift_hat,phase_sign]
    have parity := quintet_parity (values (s i) e)
    have cases5 := five_scores (values (s i) e)
    have q := coincident_quintet cell h ch _ (odd_one ch i) (s i) (bs i)
    rw [point_apply]
    by_cases n : normal (s i) e
    · have hv := parity.2.2 (cases5.2.1.mp n)
      simp only [normalFactor,if_pos n]; rw [hv] at eq; 
      have t : hat (mass ch e.val) (oddLabel i) = -10*sign (∑ j,values (s i) e j) := by omega
      rw [t]; ring
    · have hv := parity.2.1 (cases5.2.2.mp (q.resolve_left n))
      simp only [normalFactor,if_neg n]; rw [hv] at eq
      have t : hat (mass ch e.val) (oddLabel i) = 6*sign (∑ j,values (s i) e j) := by omega
      rw [t]; ring
  · intro z zd nz ne i
    have o := ordinary_D_row p ch h.comp h.aligned z nz zd
      (ordinary_outer p ch h.comp e h.eight z nz ne) s bs
    have eq := (quintet_parity (values (s i) z)).1 (o.2.2.1 (qo z zd nz ne) i)
    rw [shift_hat,phase_sign,o.1,point_apply]
    change _*(-2*(∑ j,sign (values (s i) z j)))=_
    rw [eq]; ring
end
end Binary73.Coincident52

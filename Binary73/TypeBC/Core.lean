import Binary73.Profile52

















namespace Binary73.TypeBC
open BinaryBasics Binary58 CodeArithmetic Leaf50
open Binary73.Trunk51 (qbit surplus usable outer)
open Binary73.Coincident52 (pol rad nZero indic gauss mixed punctIndic remainder radSpace
  shift_sum cancel_shift shift_swap)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {C : BinaryCode 73} {U : Submodule F C}


structure ParentCore (C : BinaryCode 73) (U : Submodule F C) : Prop where
  rank8 : rank C = 8
  even : EvenCode C
  flag : Intrinsic.FlagEnd01 C U
  outside : Intrinsic.NoOuterThree U
  delta144 : Intrinsic.delta C = 144
  distance : HasMinDistanceAtLeast C 34

theorem ofParent (p : Trunk51.Parent C U) : ParentCore C U :=
  ⟨p.rank8,p.even,p.flag,p.outside,p.delta144,p.distance⟩



theorem qbit_add (p : ParentCore C U) (x y : C) :
    qbit (x.val+y.val) = qbit x.val + qbit y.val + dot x.val y.val := by
  have hw := weight_add x.val y.val
  obtain ⟨i,hi⟩ := p.even x
  obtain ⟨j,hj⟩ := p.even y
  obtain ⟨k,hk⟩ := p.even (x+y)
  change wt (x.val+y.val) = 2*k at hk
  change wt (x.val+y.val) + 2*overlap x.val y.val = wt x.val+wt y.val at hw
  unfold qbit
  change _ = _ + _ + ∑ t, x.val t*y.val t
  rw [←overlap_mod,←Nat.cast_add,←Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  change _ % 2 = _ % 2
  omega

theorem qzero (p : ParentCore C U) (z : C) : qbit z.val = 0 ↔ wt z.val%4=0 := by
  unfold qbit; rw [ZMod.natCast_eq_zero_iff]; have := p.even z; omega

theorem support_size (p : ParentCore C U) : (Intrinsic.support U)ᶜ.card = 8 := by
  obtain ⟨V,_,last,_,hs⟩ := p.flag
  have h : (Intrinsic.support U).card = 65 := last ▸ hs 3
  rw [Finset.card_compl,h]; decide

theorem full_parent {Q : Submodule F C} (p : ParentCore C U) (e : Q) (w : outer U e.val=8) :
    full C := by
  let S := (Intrinsic.support U)ᶜ
  have eq : S.filter (fun j => e.val.val j≠0)=S := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by change (Intrinsic.support U)ᶜ.card ≤ outer U e.val; rw [support_size p,w])
  intro j zero
  have out : j∈S := by
    simp only [S,Intrinsic.support,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_not]
    exact fun u => DFunLike.congr_fun zero u.val
  have hj : j ∈ S.filter (fun t => e.val.val t≠0) := eq.symm ▸ out
  exact (Finset.mem_filter.mp hj).2 (DFunLike.congr_fun zero e.val)

theorem global_pairs (heavy : Heavy71) (p : ParentCore C U) (fullC : full C) (c : C) (cn : c≠0) :
    (∑ x : C, usable x*usable (x+c))=3960-60*(wt c.val:ℤ) := by
  have cardC : Fintype.card C=256 := by
    rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from p.rank8]; decide
  let A (x : C) := ∑ i, sign (x.val i)
  have first : (∑ x : C,A x)=0 := by
    unfold A; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have h := char_sum (G:=C) (column C j)
    rw [if_neg (fullC j)] at h; exact h
  have firstShift : (∑ x : C,A (x+c))=0 :=
    (Equiv.sum_comp (Equiv.addRight c) A).trans first
  have orth (i j : Fin 73) : (∑ x : C,sign (x.val i)*sign (x.val j))=if i=j then 256 else 0 := by
    have h := char_sum (G:=C) (column C i + column C j)
    have iff : column C i + column C j = 0 ↔ i=j := by
      constructor
      · intro z
        by_contra ne; apply no_repeated_nonzero heavy C p.rank8 p.even p.distance ne (fullC i)
        ext x; exact (by decide : ∀ a b : F,a+b=0 → a=b) _ _ (DFunLike.congr_fun z x)
      · rintro rfl; ext x; exact (by decide : ∀ t : F,t+t=0) _
    rw [if_congr iff rfl rfl,cardC] at h
    simp_rw [←sign_add]; exact h
  have prod (x : C) : A x * A (x+c) =
      ∑ j, ∑ i, sign (c.val j)*(sign (x.val i)*sign (x.val j)) := by
    unfold A; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    simp only [Submodule.coe_add,Pi.add_apply,sign_add]; ring
  have gram : (∑ x : C,A x*A (x+c))=256*A c := by
    simp_rw [prod]; rw [Finset.sum_comm]
    conv_lhs => enter [2,j]; rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,orth]
    simp [A,Finset.mul_sum,mul_comm]
  have signed (x : C) : 2*surplus x=5-A x := by
    have h : A x = 73-2*(wt x.val:ℤ) := signed_univ x.val
    unfold surplus; omega
  have prodS (x : C) : 4*(surplus x*surplus (x+c))=25-5*A x-5*A (x+c)+A x*A (x+c) := by
    calc
      _ = (2*surplus x)*(2*surplus (x+c)) := by ring
      _ = _ := by rw [signed,signed]; ring
  have total : 4*(∑ x : C,surplus x*surplus (x+c))=256*(98-2*(wt c.val:ℤ)) := by
    rw [Finset.mul_sum]
    simp_rw [prodS]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,first,firstShift,gram,
      Finset.sum_const,Finset.card_univ,cardC,nsmul_eq_mul]
    have ac : A c = 73-2*(wt c.val:ℤ) := signed_univ _
    rw [ac]; ring
  have diagonal (x : C) : x+c=0 ↔ x=c := ⟨fun h => Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val h)),
    fun h => by rw [h]; ext i; exact (by decide : ∀ t : F,t+t=0) _⟩
  have correction (x : C) : usable x*usable (x+c) = surplus x*surplus (x+c)+
      (if x=0 then 34*surplus c else 0)+(if x=c then 34*surplus c else 0) := by
    by_cases x0 : x=0
    · subst x; simp [usable,surplus,wt,Ne.symm cn]
    by_cases xc : x=c
    · have xc0 := (diagonal x).mpr xc
      rw [xc0,xc]; simp [usable,surplus,wt,cn]; ring
    · simp [usable,x0,xc,mt (diagonal x).mp xc]
  simp_rw [correction]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,surplus]
  unfold surplus at total
  omega



theorem cardC (p : ParentCore C U) : Fintype.card C=256 := by
  rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F C=8 from p.rank8]; decide
theorem sum_indic (p : ParentCore C U) : (∑ x : C,indic x)=144 := by
  simpa [indic,qzero p,Intrinsic.delta,Finset.sum_boole] using
    (show (Intrinsic.delta C:ℤ)=144 from by exact_mod_cast p.delta144)
theorem unshifted (p : ParentCore C U) : gauss (0:C →+ F)=32 := by
  have eq (x : C) : sign (qbit x.val)=2*indic x-1 := by unfold sign indic; split_ifs <;> decide
  simp [gauss,eq,Finset.sum_sub_distrib,←Finset.mul_sum,sum_indic p,cardC p]

theorem shift_gauss (p : ParentCore C U) (l : C →+ F) (r : C) (inR : r∈rad C) :
    gauss l=sign (qbit r.val+l r)*gauss l := by
  have zero := (Finset.mem_filter.mp inR).2
  have re := Equiv.sum_comp (Equiv.addRight r) (fun x : C => sign (qbit x.val + l x))
  change (∑ x : C,sign (qbit (x.val+r.val)+l (x+r)))=gauss l at re
  have one (x : C) : sign (qbit (x.val+r.val)+l (x+r)) =
      sign (qbit r.val+l r)*sign (qbit x.val+l x) := by
    rw [qbit_add p,map_add,←sign_add]
    have b : dot x.val r.val=0 := DFunLike.congr_fun zero x
    rw [b,add_zero]; exact congrArg sign ((by decide : ∀ a b c d : F,a+b+(c+d)=b+d+(a+c)) _ _ _ _)
  exact re.symm.trans ((Finset.sum_congr rfl (fun x _ => one x)).trans (Finset.mul_sum ..).symm)
theorem qrad (p : ParentCore C U) (r : C) (hr : r∈rad C) : qbit r.val=0 := by
  have eq := shift_gauss p 0 r hr
  rw [unshifted p] at eq
  simpa [sign] using (show qbit r.val=0 from by
    by_contra h; simpa [sign,h] using eq)
theorem square_gauss (p : ParentCore C U) (l : C →+ F) :
    gauss l ^ 2 = 256 * ∑ r ∈ rad C,sign (l r) := by
  let g (x : C) := sign (qbit x.val+l x)
  have pairs : gauss l^2=∑ x : C,∑ r : C,g x*g (x+r) := by
    change (∑ x,g x)^2=_
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun z => g x*g z)).symm
  have pr (x r : C) : g x*g (x+r)=sign (qbit r.val+l r)*sign (pol r x) := by
    change sign (qbit x.val+l x)*sign (qbit (x.val+r.val)+l (x+r))=_
    rw [qbit_add p,map_add,←sign_add,←sign_add]
    have eq (a b c d f : F) : (a+b)+(a+c+d+(b+f))=(c+f)+d := by
      revert a b c d f; decide
    exact congrArg sign (eq ..)
  rw [pairs,Finset.sum_comm]; simp_rw [pr,←Finset.mul_sum,char_sum,cardC p]
  unfold rad; rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  by_cases eq : pol r=0
  · have hr : r∈rad C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    simp [eq,qrad p r hr,mul_comm]
  · simp [eq]
theorem card_rad (p : ParentCore C U) : (rad C).card=4 := by
  have eq := square_gauss p 0
  rw [unshifted p] at eq
  simp [sign] at eq; omega

theorem gauss_bound (p : ParentCore C U) (l : C →+ F) : |gauss l| ≤ 32 := by
  have up := Finset.sum_le_sum (s:=rad C) (fun r _ => (show sign (l r)≤1 by unfold sign; split <;> decide))
  simp [card_rad p] at up
  have sq := square_gauss p l
  rw [abs_le]; constructor <;> nlinarith

theorem twice_mixed (p : ParentCore C U) (l : C →+ F) (ne : l≠0) :
    2*mixed l=gauss l := by
  have one (x : C) : 2*(indic x*sign (l x))=sign (l x)+sign (qbit x.val+l x) := by
    rw [sign_add]; change 2*((if qbit x.val=0 then 1 else 0)*_)=_
    by_cases q : qbit x.val=0 <;> simp [q,sign] <;> split_ifs <;> decide
  unfold mixed; rw [Finset.mul_sum]; simp_rw [one,Finset.sum_add_distrib,char_sum,if_neg ne,zero_add]
  rfl

theorem outside_vanish (p : ParentCore C U) (l : C →+ F) (r : C) (rR : r∈rad C) (one : l r≠0) :
    gauss l=0 := by
  have eq := shift_gauss p l r rR
  rw [qrad p r rR,zero_add] at eq
  simp [sign,one] at eq; omega



theorem weight_mixed (p : ParentCore C U) (hf : full C) (c : C) :
    2*(∑ x : C,surplus x*indic (x+c)) ≥ 720-16*(nZero C:ℤ) := by
  let T (j : Fin 73) := sign (c.val j)*mixed (column C j)
  have col (j : Fin 73) : T j ≤ if ∀ r∈rad C,r.val j=0 then 16 else 0 := by
    have eq := twice_mixed p (column C j) (hf j)
    by_cases hz : ∀ r∈rad C,r.val j=0
    · rw [if_pos hz]; have up := gauss_bound p (column C j)
      rw [abs_le] at up
      rcases (by decide : ∀ v : F, sign v=1 ∨ sign v= -1) (c.val j) with e|e <;> simp [T,e] <;> omega
    · push Not at hz
      obtain ⟨r,hr,rj⟩ := hz
      have g0 := outside_vanish p (column C j) r hr rj
      have m0 : mixed (column C j)=0 := by omega
      simp [T,m0]; split <;> decide
  have up := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => col j)
  have count : (∑ j : Fin 73,if ∀ r∈rad C,r.val j=0 then 16 else (0:ℤ))=16*(nZero C:ℤ) := by
    simp [nZero,Finset.sum_ite,mul_comm]
  rw [count] at up
  have sl (x : C) : 2*surplus (x+c) = 5-∑ j,sign ((x+c).val j) := by
    have h : (∑ j,sign ((x+c).val j)) = 73-2*(wt (x+c).val:ℤ) := signed_univ _
    unfold surplus; omega
  have cross (x : C) : 2*(indic x*surplus (x+c)) =
      5*indic x-∑ j,(sign (c.val j)*(indic x*sign (x.val j))) := by
    rw [show 2*(indic x*surplus (x+c))=indic x*(2*surplus (x+c)) by ring,sl,mul_sub,Finset.mul_sum]
    simp only [Submodule.coe_add,Pi.add_apply,sign_add]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro j _; ring
  rw [shift_swap,Finset.mul_sum]
  simp_rw [cross,Finset.sum_sub_distrib,←Finset.mul_sum,sum_indic p]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  change 5*144 - ∑ j,T j ≥ _
  omega

theorem indicator_pairs (p : ParentCore C U) (c : C) :
    (∑ x : C,indic x*indic (x+c))=if c∈rad C then 144 else 80 := by
  have diff (x : C) : 1-2*(indic x+indic (x+c)-2*(indic x*indic (x+c))) =
      sign (qbit c.val)*sign (pol c x) := by
    have h : qbit (x+c).val = qbit x.val+qbit c.val+pol c x := qbit_add p x c
    unfold indic; rw [h]
    exact (by decide : ∀ a b d : F, (1:ℤ)-2*((if a=0 then 1 else 0)+(if a+b+d=0 then 1 else 0)-
      2*((if a=0 then 1 else 0)*(if a+b+d=0 then 1 else 0)))=sign b*sign d) _ _ _
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => diff x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,cardC p,nsmul_eq_mul,mul_one,sum_indic p,shift_sum,char_sum] at eq
  by_cases h : c∈rad C
  · rw [if_pos h]; have z := (Finset.mem_filter.mp h).2
    rw [if_pos z,qrad p c h] at eq; norm_num [sign] at eq; omega
  · rw [if_neg h]; have z : pol c≠0 := fun eq => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    rw [if_neg z] at eq; omega

theorem rem_nonnegative (p : ParentCore C U) (x : C) : 0≤remainder x := by
  by_cases z : x=0
  · simp [remainder,usable,punctIndic,z]
  · have d := p.distance x.val x.property (fun h => z (Subtype.ext h))
    change 34 ≤ wt x.val at d
    by_cases q : qbit x.val=0
    · have mod4 := (qzero p x).mp q
      simp [remainder,usable,punctIndic,indic,surplus,z,q]; omega
    · simp [remainder,usable,punctIndic,indic,surplus,z,q]; omega

theorem weight_bound (heavy : Heavy71) (p : ParentCore C U) (hf : full C) (c : C) (cn : c≠0) :
    14*(wt c.val:ℤ) ≤ (if c∈rad C then 704 else if qbit c.val=0 then 640 else 676)+8*(nZero C:ℤ) := by
  have eq0 (x : C) : x+c=0 ↔ x=c := ⟨fun h => Subtype.ext ((add_eq_zero_iff_eq _ _).mp (congrArg Subtype.val h)),
    fun h => by subst x; ext i; exact (by decide : ∀ a : F,a+a=0) _⟩
  have mx (x : C) : usable x*punctIndic (x+c)=surplus x*indic (x+c)+
      (if x=0 then 34*indic c else 0)-(if x=c then surplus c else 0) := by
    by_cases z : x=0
    · subst x; simp [usable,punctIndic,surplus,wt,cn,Ne.symm cn]
    by_cases ec : x=c
    · rw [(eq0 x).mpr ec,ec]; simp [usable,punctIndic,indic,qbit,wt,cn]
    · simp [usable,punctIndic,z,ec,mt (eq0 x).mp ec]
  have ac (x : C) : punctIndic x*punctIndic (x+c) = indic x*indic (x+c)-
      (if x=0 then indic c else 0)-(if x=c then indic c else 0) := by
    by_cases z : x=0
    · subst x; simp [punctIndic,indic,qbit,wt,cn,Ne.symm cn]
    by_cases ec : x=c
    · rw [(eq0 x).mpr ec,ec]; simp [punctIndic,indic,qbit,wt,cn]
    · simp [punctIndic,z,ec,mt (eq0 x).mp ec]
  have expand (x : C) : remainder x*remainder (x+c)=usable x*usable (x+c)
      -2*(usable x*punctIndic (x+c))-2*(punctIndic x*usable (x+c))+4*(punctIndic x*punctIndic (x+c)) := by
    unfold remainder; ring
  have pos := Finset.sum_nonneg (s:=Finset.univ) (fun x _ => mul_nonneg (rem_nonnegative p x) (rem_nonnegative p (x+c)))
  simp_rw [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at pos
  rw [←shift_swap usable punctIndic,global_pairs heavy p hf c cn] at pos
  simp only [mx,ac,Finset.sum_add_distrib,Finset.sum_sub_distrib] at pos
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,indicator_pairs p,surplus] at pos
  have low := weight_mixed p hf c
  change _ ≤ 2*∑ x : C,((wt x.val:ℤ)-34)*indic (x+c) at low
  by_cases r : c∈rad C
  · rw [if_pos r]; have q := qrad p c r
    rw [if_pos r,show indic c=1 by simp [indic,q]] at pos; omega
  · rw [if_neg r] at pos ⊢
    by_cases q : qbit c.val=0
    · rw [if_pos q]; rw [show indic c=1 by simp [indic,q]] at pos; omega
    · rw [if_neg q]; rw [show indic c=0 by simp [indic,q]] at pos; omega



theorem rad_weight_sum (p : ParentCore C U) :
    (∑ r ∈ rad C,(wt r.val:ℤ))=2*(73-(nZero C:ℤ)) := by
  let V := radSpace C
  have eq (r : C) : r∈rad C ↔ r∈V := by simp [rad,V,radSpace]
  have nc : Fintype.card V=4 := (Fintype.card_ofFinset (rad C) eq).trans (card_rad p)
  letI : AddCommGroup C := Submodule.addCommGroup (R:=F) (M:=Word 73) C
  letI : AddCommGroup V := Submodule.addCommGroup (R:=F) (M:=C) V
  let S := Finset.univ.filter (fun j : Fin 73 => ∀ r∈rad C,r.val j=0)
  have row (j : Fin 73) : ∑ r : V,sign (r.val.val j)=if j∈S then 4 else 0 := by
    let l : V →+ F := (column C j).comp V.subtype.toAddMonoidHom
    have iff : l=0 ↔ j∈S := by
      constructor
      · intro z; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
        intro r hr; exact DFunLike.congr_fun z (⟨r,(eq r).mp hr⟩:V)
      · intro h; ext r; exact (Finset.mem_filter.mp h).2 r.val ((eq r.val).mpr r.property)
    have h := char_sum l; rw [if_congr iff rfl rfl,nc] at h; exact h
  have gram := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => row j)
  rw [Finset.sum_comm] at gram
  have w (r : V) : (∑ j,sign (r.val.val j))=73-2*(wt r.val.val:ℤ) := signed_univ _
  simp only [w,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nc,
    nsmul_eq_mul] at gram
  have rhs : (∑ j : Fin 73,if j∈S then 4 else (0:ℤ))=4*(nZero C:ℤ) := by simp [Finset.sum_ite,S,nZero,mul_comm]
  rw [rhs] at gram
  rw [Finset.sum_subtype (rad C) eq (fun r : C => (wt r.val:ℤ))]
  change 4*73-2*(∑ r : V,(wt r.val.val:ℤ))=4*(nZero C:ℤ) at gram
  change (∑ r : V,(wt r.val.val:ℤ))=_
  omega

theorem root_budget (p : ParentCore C U) (c : C) (hr : c∈rad C) (cn : c≠0) :
    2*(nZero C:ℤ) ≤ 74-(wt c.val:ℤ) := by
  let S := (rad C).erase 0
  have z0 : (0:C)∈rad C := by simp [rad]; ext; simp [pol,dot]
  have cm : c∈S := Finset.mem_erase.mpr ⟨cn,hr⟩
  have card : (S.erase c).card=2 := by rw [Finset.card_erase_of_mem cm,show S.card=3 by dsimp [S]; rw [Finset.card_erase_of_mem z0,card_rad p]]
  have rest := Finset.sum_le_sum (s:=S.erase c) (g:=fun r : C => (wt r.val:ℤ)) (f:=fun _ => (36:ℤ)) (fun r hm => by
    have rr := Finset.mem_erase.mp (Finset.mem_erase.mp hm).2
    have d := p.distance r.val r.property (fun h => rr.1 (Subtype.ext h))
    have q := (qzero p r).mp (qrad p r rr.2)
    change 34≤wt r.val at d; omega)
  simp [card] at rest
  have sum1 := Finset.sum_erase_add _ (fun r : C => (wt r.val:ℤ)) z0
  have sum2 := Finset.sum_erase_add _ (fun r : C => (wt r.val:ℤ)) cm
  have zeroW : wt (0:C).val=0 := by simp [wt]
  rw [zeroW,rad_weight_sum p] at sum1
  change ((∑ r ∈ S,(wt r.val:ℤ))+(0:Nat))=_ at sum1
  omega

theorem budget19 (p : ParentCore C U) : nZero C≤19 := by
  have z : (0:C)∈rad C := by simp [rad]; ext; simp [pol,dot]
  have card : ((rad C).erase 0).card=3 := by rw [Finset.card_erase_of_mem z,card_rad p]
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<((rad C).erase 0).card by omega)
  obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hr
  have d := p.distance r.val r.property (fun eq => nz (Subtype.ext eq))
  change 34≤wt r.val at d
  have mod4 := (qzero p r).mp (qrad p r mem)
  have bound := root_budget p r mem nz
  omega


theorem weight_cap (heavy : Heavy71) (p : ParentCore C U) (hf : full C) (c : C) : wt c.val≤58 := by
  by_cases zero : c=0
  · simp [zero,wt]
  have up := weight_bound heavy p hf c zero
  have n := budget19 p
  have even := p.even c
  by_cases r : c∈rad C
  · rw [if_pos r] at up
    have := root_budget p c r zero; omega
  · rw [if_neg r] at up
    by_cases q : qbit c.val=0
    · rw [if_pos q] at up; omega
    · rw [if_neg q] at up; have mod4 := mt (qzero p c).mpr q; omega

end
end Binary73.TypeBC

#print axioms Binary73.TypeBC.weight_cap
#print axioms Binary73.TypeBC.full_parent

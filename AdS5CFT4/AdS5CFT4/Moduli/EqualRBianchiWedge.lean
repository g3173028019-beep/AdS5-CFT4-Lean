import AdS5CFT4.Moduli.EqualRBianchiChart
/-! Independent exterior expansion of the nonlinear equal-electric
five-form on the open squared-polar chart. Product signs use the
same actual ordered wedge basis and shuffle as the original D3
Hodge pairing. The 15 coefficient table used for real derivatives is
derived, rather than being a free replacement of the field. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open Finset Real IIB.RR
open scoped BigOperators

def pairWedge {m n:ℕ}(I:Sub m)(J:Sub n)(S:Sub (m+n)):ℝ:=
  if Disjoint I.val J.val then
    if S.val=I.val∪J.val then (shuffle I.val J.val:ℝ) else 0
  else 0

def tripleWedge {m n p:ℕ}(I:Sub m)(J:Sub n)(K:Sub p)(S:Sub (m+n+p)):ℝ:=
  if Disjoint I.val J.val then
    if Disjoint (I.val∪J.val) K.val then
      if S.val=I.val∪J.val∪K.val then
        (shuffle I.val J.val:ℝ)*(shuffle (I.val∪J.val) K.val:ℝ) else 0
    else 0
  else 0

theorem pairWedge_zero {m n:ℕ}(I:Sub m)(J:Sub n)(S:Sub (m+n))
    (h:¬Disjoint I.val J.val):pairWedge I J S=0:=by simp [pairWedge,h]

theorem pairWedge_read {m n:ℕ}(I:Sub m)(J:Sub n)(T S:Sub (m+n))(v:ℤ)
    (h:Disjoint I.val J.val)(e:I.val∪J.val=T.val)(s:shuffle I.val J.val=v):
    pairWedge I J S=(v:ℝ)*volumeGen T S:=by
  rw [pairWedge,if_pos h,e,s]
  by_cases hS:S=T
  · simp [hS,volumeGen]
  · have hval:S.val≠T.val:= fun c=>hS (Subtype.ext c)
    simp [hval,hS,volumeGen]

theorem triple_first_zero {m n p:ℕ}(I:Sub m)(J:Sub n)(K:Sub p)(S:Sub (m+n+p))
    (h:¬Disjoint I.val J.val):tripleWedge I J K S=0:=by simp [tripleWedge,h]

theorem triple_factor {m n p:ℕ}(I:Sub m)(J:Sub n)(T:Sub (m+n))(K:Sub p)
    (S:Sub (m+n+p))(v:ℤ)(h:Disjoint I.val J.val)(e:I.val∪J.val=T.val)
    (s:shuffle I.val J.val=v):tripleWedge I J K S=(v:ℝ)*pairWedge T K S:=by
  rw [tripleWedge,if_pos h,e,s,pairWedge]
  split_ifs <;> simp_all

def jslot(k:Fin 4):Sub 2:= ![⟨{5,7},by decide⟩,⟨{5,9},by decide⟩,
  ⟨{6,8},by decide⟩,⟨{6,9},by decide⟩] k
def jcoef(k:Fin 4):ℝ:= ![1/2,-1/2,1/2,-1/2] k
def tslot(k:Fin 4):Sub 1:= ![⟨{7},by decide⟩,⟨{8},by decide⟩,
  ⟨{9},by decide⟩,⟨{0},by decide⟩] k
def tcoef(L H a:ℝ)(x:Chart)(k:Fin 4):ℝ:= ![L*x 5,L*x 6,L*(1-x 5-x 6),
  Charge.phi H a (x 1)/sqrt 3] k
def j2slot(k:Fin 3):Sub 4:= ![⟨{5,6,7,8},by decide⟩,⟨{5,6,7,9},by decide⟩,
  ⟨{5,6,8,9},by decide⟩] k
def ex2:Sub 2:=⟨{0,1},by decide⟩
def ex3:Sub 3:=⟨{2,3,4},by decide⟩
def ejSlot(k:Fin 4):Sub 4:= ![⟨{0,1,5,7},by decide⟩,⟨{0,1,5,9},by decide⟩,
  ⟨{0,1,6,8},by decide⟩,⟨{0,1,6,9},by decide⟩] k

/-- True J∧J coefficients from all ordered products, retaining the
independent last 1-form. -/
theorem J2_wedge_theta (c:Fin 4)(S:Sub 5):
    (∑a:Fin 4,∑b:Fin 4,jcoef a*jcoef b*tripleWedge (jslot a) (jslot b) (tslot c) S)=
      -1/2*pairWedge (j2slot 0) (tslot c) S+
      1/2*pairWedge (j2slot 1) (tslot c) S-
      1/2*pairWedge (j2slot 2) (tslot c) S:=by
  have h00:=triple_first_zero (jslot 0) (jslot 0) (tslot c) S (by decide)
  have h01:=triple_first_zero (jslot 0) (jslot 1) (tslot c) S (by decide)
  have h02:=triple_factor (jslot 0) (jslot 2) (j2slot 0) (tslot c) S (-1) (by decide) (by decide) (by decide)
  have h03:=triple_factor (jslot 0) (jslot 3) (j2slot 1) (tslot c) S (-1) (by decide) (by decide) (by decide)
  have h10:=triple_first_zero (jslot 1) (jslot 0) (tslot c) S (by decide)
  have h11:=triple_first_zero (jslot 1) (jslot 1) (tslot c) S (by decide)
  have h12:=triple_factor (jslot 1) (jslot 2) (j2slot 2) (tslot c) S 1 (by decide) (by decide) (by decide)
  have h13:=triple_first_zero (jslot 1) (jslot 3) (tslot c) S (by decide)
  have h20:=triple_factor (jslot 2) (jslot 0) (j2slot 0) (tslot c) S (-1) (by decide) (by decide) (by decide)
  have h21:=triple_factor (jslot 2) (jslot 1) (j2slot 2) (tslot c) S 1 (by decide) (by decide) (by decide)
  have h22:=triple_first_zero (jslot 2) (jslot 2) (tslot c) S (by decide)
  have h23:=triple_first_zero (jslot 2) (jslot 3) (tslot c) S (by decide)
  have h30:=triple_factor (jslot 3) (jslot 0) (j2slot 1) (tslot c) S (-1) (by decide) (by decide) (by decide)
  have h31:=triple_first_zero (jslot 3) (jslot 1) (tslot c) S (by decide)
  have h32:=triple_first_zero (jslot 3) (jslot 2) (tslot c) S (by decide)
  have h33:=triple_first_zero (jslot 3) (jslot 3) (tslot c) S (by decide)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change ((jcoef 0*jcoef 0*tripleWedge (jslot 0) (jslot 0) (tslot c) S) + ((jcoef 0*jcoef 1*tripleWedge (jslot 0) (jslot 1) (tslot c) S) + ((jcoef 0*jcoef 2*tripleWedge (jslot 0) (jslot 2) (tslot c) S) + (jcoef 0*jcoef 3*tripleWedge (jslot 0) (jslot 3) (tslot c) S)))) + (((jcoef 1*jcoef 0*tripleWedge (jslot 1) (jslot 0) (tslot c) S) + ((jcoef 1*jcoef 1*tripleWedge (jslot 1) (jslot 1) (tslot c) S) + ((jcoef 1*jcoef 2*tripleWedge (jslot 1) (jslot 2) (tslot c) S) + (jcoef 1*jcoef 3*tripleWedge (jslot 1) (jslot 3) (tslot c) S)))) + (((jcoef 2*jcoef 0*tripleWedge (jslot 2) (jslot 0) (tslot c) S) + ((jcoef 2*jcoef 1*tripleWedge (jslot 2) (jslot 1) (tslot c) S) + ((jcoef 2*jcoef 2*tripleWedge (jslot 2) (jslot 2) (tslot c) S) + (jcoef 2*jcoef 3*tripleWedge (jslot 2) (jslot 3) (tslot c) S)))) + ((jcoef 3*jcoef 0*tripleWedge (jslot 3) (jslot 0) (tslot c) S) + ((jcoef 3*jcoef 1*tripleWedge (jslot 3) (jslot 1) (tslot c) S) + ((jcoef 3*jcoef 2*tripleWedge (jslot 3) (jslot 2) (tslot c) S) + (jcoef 3*jcoef 3*tripleWedge (jslot 3) (jslot 3) (tslot c) S))))))=_
  rw [h00,h01,h02,h03,h10,h11,h12,h13,h20,h21,h22,h23,h30,h31,h32,h33]
  norm_num [jcoef]
  ring

def rawInternalVolume(L H a:ℝ)(x:Chart)(S:Sub 5):ℝ:=
  ∑c:Fin 4,tcoef L H a x c*(∑i:Fin 4,∑j:Fin 4,jcoef i*jcoef j*
    tripleWedge (jslot i) (jslot j) (tslot c) S)

theorem internalVolume_slots(L H a:ℝ)(x:Chart)(S:Sub 5):
    rawInternalVolume L H a x S=
      -L/2*volumeGen S5 S+
      Charge.phi H a (x 1)/sqrt 3*(-1/2*volumeGen (chartSlot 2) S+
      1/2*volumeGen (chartSlot 3) S-1/2*volumeGen (chartSlot 4) S):=by
  unfold rawInternalVolume
  simp_rw [J2_wedge_theta]
  have h00:=pairWedge_zero (j2slot 0) (tslot 0) S (by decide)
  have h01:=pairWedge_zero (j2slot 0) (tslot 1) S (by decide)
  have h02:=pairWedge_read (j2slot 0) (tslot 2) (chartSlot 1) S 1 (by decide) (by decide) (by decide)
  have h03:=pairWedge_read (j2slot 0) (tslot 3) (chartSlot 2) S 1 (by decide) (by decide) (by decide)
  have h10:=pairWedge_zero (j2slot 1) (tslot 0) S (by decide)
  have h11:=pairWedge_read (j2slot 1) (tslot 1) (chartSlot 1) S (-1) (by decide) (by decide) (by decide)
  have h12:=pairWedge_zero (j2slot 1) (tslot 2) S (by decide)
  have h13:=pairWedge_read (j2slot 1) (tslot 3) (chartSlot 3) S 1 (by decide) (by decide) (by decide)
  have h20:=pairWedge_read (j2slot 2) (tslot 0) (chartSlot 1) S 1 (by decide) (by decide) (by decide)
  have h21:=pairWedge_zero (j2slot 2) (tslot 1) S (by decide)
  have h22:=pairWedge_zero (j2slot 2) (tslot 2) S (by decide)
  have h23:=pairWedge_read (j2slot 2) (tslot 3) (chartSlot 4) S 1 (by decide) (by decide) (by decide)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (tcoef L H a x 0*(-1/2*pairWedge (j2slot 0) (tslot 0) S + 1/2*pairWedge (j2slot 1) (tslot 0) S - 1/2*pairWedge (j2slot 2) (tslot 0) S)) + ((tcoef L H a x 1*(-1/2*pairWedge (j2slot 0) (tslot 1) S + 1/2*pairWedge (j2slot 1) (tslot 1) S - 1/2*pairWedge (j2slot 2) (tslot 1) S)) + ((tcoef L H a x 2*(-1/2*pairWedge (j2slot 0) (tslot 2) S + 1/2*pairWedge (j2slot 1) (tslot 2) S - 1/2*pairWedge (j2slot 2) (tslot 2) S)) + (tcoef L H a x 3*(-1/2*pairWedge (j2slot 0) (tslot 3) S + 1/2*pairWedge (j2slot 1) (tslot 3) S - 1/2*pairWedge (j2slot 2) (tslot 3) S))))=_
  rw [h00,h01,h02,h03,h10,h11,h12,h13,h20,h21,h22,h23]
  norm_num [tcoef]
  change _ = -L/2*volumeGen (chartSlot 1) S+_
  ring

theorem starExternal_slots(S:Sub 5):
    (∑i:Fin 4,jcoef i*pairWedge ex3 (jslot i) S)=
    1/2*(volumeGen (chartSlot 5) S-volumeGen (chartSlot 6) S+
      volumeGen (chartSlot 7) S-volumeGen (chartSlot 8) S):=by
  have h0:=pairWedge_read ex3 (jslot 0) (chartSlot 5) S 1 (by decide) (by decide) (by decide)
  have h1:=pairWedge_read ex3 (jslot 1) (chartSlot 6) S 1 (by decide) (by decide) (by decide)
  have h2:=pairWedge_read ex3 (jslot 2) (chartSlot 7) S 1 (by decide) (by decide) (by decide)
  have h3:=pairWedge_read ex3 (jslot 3) (chartSlot 8) S 1 (by decide) (by decide) (by decide)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (jcoef 0*pairWedge ex3 (jslot 0) S) + ((jcoef 1*pairWedge ex3 (jslot 1) S) + ((jcoef 2*pairWedge ex3 (jslot 2) S) + (jcoef 3*pairWedge ex3 (jslot 3) S)))=_
  rw [h0,h1,h2,h3]
  norm_num [jcoef]
  ring

theorem exJ_factor(a:Fin 4)(b:Fin 4)(S:Sub 5):
    tripleWedge ex2 (jslot a) (tslot b) S=pairWedge (ejSlot a) (tslot b) S:=by
  have h:(∀i:Fin 4,Disjoint ex2.val (jslot i).val):=by decide
  have e:(∀i:Fin 4,ex2.val∪(jslot i).val=(ejSlot i).val):=by decide
  have q:(∀i:Fin 4,shuffle ex2.val (jslot i).val=1):=by decide
  simpa only [Int.cast_one,one_mul] using
    triple_factor ex2 (jslot a) (ejSlot a) (tslot b) S 1 (h a) (e a) (q a)

def rawElectricVolume(L H a:ℝ)(x:Chart)(S:Sub 5):ℝ:=
  ∑i:Fin 4,∑j:Fin 4,jcoef i*tcoef L H a x j*tripleWedge ex2 (jslot i) (tslot j) S

theorem electricVolume_slots(L H a:ℝ)(x:Chart)(S:Sub 5):
    rawElectricVolume L H a x S=L/2*(
      x 6*volumeGen (chartSlot 9) S+(1-x 6)*volumeGen (chartSlot 10) S+
      x 6*volumeGen (chartSlot 11) S-x 5*volumeGen (chartSlot 12) S+
      x 5*volumeGen (chartSlot 13) S+(1-x 5)*volumeGen (chartSlot 14) S):=by
  unfold rawElectricVolume
  simp_rw [exJ_factor]
  have h00:=pairWedge_zero (ejSlot 0) (tslot 0) S (by decide)
  have h01:=pairWedge_read (ejSlot 0) (tslot 1) (chartSlot 9) S 1 (by decide) (by decide) (by decide)
  have h02:=pairWedge_read (ejSlot 0) (tslot 2) (chartSlot 10) S 1 (by decide) (by decide) (by decide)
  have h03:=pairWedge_zero (ejSlot 0) (tslot 3) S (by decide)
  have h10:=pairWedge_read (ejSlot 1) (tslot 0) (chartSlot 10) S (-1) (by decide) (by decide) (by decide)
  have h11:=pairWedge_read (ejSlot 1) (tslot 1) (chartSlot 11) S (-1) (by decide) (by decide) (by decide)
  have h12:=pairWedge_zero (ejSlot 1) (tslot 2) S (by decide)
  have h13:=pairWedge_zero (ejSlot 1) (tslot 3) S (by decide)
  have h20:=pairWedge_read (ejSlot 2) (tslot 0) (chartSlot 12) S (-1) (by decide) (by decide) (by decide)
  have h21:=pairWedge_zero (ejSlot 2) (tslot 1) S (by decide)
  have h22:=pairWedge_read (ejSlot 2) (tslot 2) (chartSlot 14) S 1 (by decide) (by decide) (by decide)
  have h23:=pairWedge_zero (ejSlot 2) (tslot 3) S (by decide)
  have h30:=pairWedge_read (ejSlot 3) (tslot 0) (chartSlot 13) S (-1) (by decide) (by decide) (by decide)
  have h31:=pairWedge_read (ejSlot 3) (tslot 1) (chartSlot 14) S (-1) (by decide) (by decide) (by decide)
  have h32:=pairWedge_zero (ejSlot 3) (tslot 2) S (by decide)
  have h33:=pairWedge_zero (ejSlot 3) (tslot 3) S (by decide)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change ((jcoef 0*tcoef L H a x 0*pairWedge (ejSlot 0) (tslot 0) S) + ((jcoef 0*tcoef L H a x 1*pairWedge (ejSlot 0) (tslot 1) S) + ((jcoef 0*tcoef L H a x 2*pairWedge (ejSlot 0) (tslot 2) S) + (jcoef 0*tcoef L H a x 3*pairWedge (ejSlot 0) (tslot 3) S)))) + (((jcoef 1*tcoef L H a x 0*pairWedge (ejSlot 1) (tslot 0) S) + ((jcoef 1*tcoef L H a x 1*pairWedge (ejSlot 1) (tslot 1) S) + ((jcoef 1*tcoef L H a x 2*pairWedge (ejSlot 1) (tslot 2) S) + (jcoef 1*tcoef L H a x 3*pairWedge (ejSlot 1) (tslot 3) S)))) + (((jcoef 2*tcoef L H a x 0*pairWedge (ejSlot 2) (tslot 0) S) + ((jcoef 2*tcoef L H a x 1*pairWedge (ejSlot 2) (tslot 1) S) + ((jcoef 2*tcoef L H a x 2*pairWedge (ejSlot 2) (tslot 2) S) + (jcoef 2*tcoef L H a x 3*pairWedge (ejSlot 2) (tslot 3) S)))) + ((jcoef 3*tcoef L H a x 0*pairWedge (ejSlot 3) (tslot 0) S) + ((jcoef 3*tcoef L H a x 1*pairWedge (ejSlot 3) (tslot 1) S) + ((jcoef 3*tcoef L H a x 2*pairWedge (ejSlot 3) (tslot 2) S) + (jcoef 3*tcoef L H a x 3*pairWedge (ejSlot 3) (tslot 3) S))))))=_
  rw [h00,h01,h02,h03,h10,h11,h12,h13,h20,h21,h22,h23,h30,h31,h32,h33]
  norm_num [jcoef,tcoef]
  ring

/-- Original F5 form: the first internal term uses L⁴ J∧J∧θ/2,
the magnetic dual term uses coordinate *_5F=E(r/L)³ dx₁dx₂dx₃,
and the last term uses F=−E dv∧dr, E=2a/r³. -/
def originalPolarFive(L H a:ℝ)(x:Chart)(S:Sub 5):ℝ:=
  -4/L*(x 1/L)^3*volumeGen A5 S+
    2*L^3*rawInternalVolume L H a x S+
    (L^2*Charge.fluxE a (x 1)*(x 1/L)^3/sqrt 3)*
      (∑i:Fin 4,jcoef i*pairWedge ex3 (jslot i) S)+
    L^2*Charge.fluxE a (x 1)/sqrt 3*rawElectricVolume L H a x S

theorem actual_coordinate_expansion {L H a:ℝ}{x:Chart}(lp:0<L)(rp:0<x 1)(S:Sub 5):
    originalPolarFive L H a x S=coordinateFive L H a x S:=by
  rw [originalPolarFive,internalVolume_slots,starExternal_slots,electricVolume_slots]
  have e:L^2*Charge.fluxE a (x 1)*(x 1/L)^3/sqrt 3/2=Ccoef L a:=by
    unfold Ccoef Charge.fluxE
    field_simp [lp.ne',rp.ne',show sqrt 3≠0 by positivity] <;> ring
  have E:L^2*Charge.fluxE a (x 1)/sqrt 3*(L/2)=Dcoef L a (x 1):=by
    unfold Dcoef;ring
  unfold coordinateFive
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,chartCoeff,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero]
  change _=((-4/L*(x 1/L)^3)*volumeGen (chartSlot 0) S) + (((-L^4)*volumeGen (chartSlot 1) S) + (((- (L^3*Charge.phi H a (x 1)/sqrt 3))*volumeGen (chartSlot 2) S) + (((L^3*Charge.phi H a (x 1)/sqrt 3)*volumeGen (chartSlot 3) S) + (((- (L^3*Charge.phi H a (x 1)/sqrt 3))*volumeGen (chartSlot 4) S) + (((Ccoef L a)*volumeGen (chartSlot 5) S) + (((-Ccoef L a)*volumeGen (chartSlot 6) S) + (((Ccoef L a)*volumeGen (chartSlot 7) S) + (((-Ccoef L a)*volumeGen (chartSlot 8) S) + (((Dcoef L a (x 1)*x 6)*volumeGen (chartSlot 9) S) + (((Dcoef L a (x 1)*(1-x 6))*volumeGen (chartSlot 10) S) + (((Dcoef L a (x 1)*x 6)*volumeGen (chartSlot 11) S) + (((-Dcoef L a (x 1)*x 5)*volumeGen (chartSlot 12) S) + (((Dcoef L a (x 1)*x 5)*volumeGen (chartSlot 13) S) + ((Dcoef L a (x 1)*(1-x 5))*volumeGen (chartSlot 14) S))))))))))))))
  change _=_
  rw [show volumeGen (chartSlot 0) S=volumeGen A5 S from rfl,
    show volumeGen (chartSlot 1) S=volumeGen S5 S from rfl]
  rw [show L^2*Charge.fluxE a (x 1)*(x 1/L)^3/sqrt 3=2*Ccoef L a by linarith]
  unfold Dcoef
  field_simp [show sqrt 3≠0 by positivity]
  ring

#print axioms J2_wedge_theta
#print axioms actual_coordinate_expansion
end AdS5CFT4.Moduli.EqualR

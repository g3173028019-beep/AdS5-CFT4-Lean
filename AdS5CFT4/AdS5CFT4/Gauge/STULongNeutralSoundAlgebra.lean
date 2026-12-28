import AdS5CFT4.Gauge.STULongNeutralCheck
/-! The actual neutral sound gauge invariant and its first
radial derivative obtained from the same coupled constraint
state. All projections retain the original breathing equation.
The second-order elimination is checked against the genuine
constraint rows, rather than imported as an independent
master-field hypothesis. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def nSrc(t:ℂ)(a:State15):TripleC where
  u:=24*a 3+4*t^2/nBlack t*(4*I*a 1-a 2)
  v:=48*I*a 3+4*t^2/nBlack t*2*I*a 0
  w:=24*a 4-96/nBlack t*a 3+2/nBlack t*(4*a 2/nBlack t+16*a 0-16*I*a 1/nBlack t)
theorem neutral_src(t:ℂ)(a:State15):
    uvHatSource (nJ t) (4*t^2/nBlack t) 0 t (stateFields 2 4 a)=nSrc t a:=by
  apply triple_ext <;>norm_num [uvHatSource,nJ,nSrc,uvUForce,stateFields,mom,Fin.sum_univ_three,uvHatQForce] <;>ring_nf <;>simp [I_sq]
theorem neutral_constraint(t:ℂ)(F:nBlack t≠0)(D:nDen t≠0)(a:State15):
    let e:=nMetric t a
    4*I*e.v-2*e.w=(nSrc t a).u∧
    -4*I*e.u-2/nBlack t*e.v=(nSrc t a).v∧
    6*e.u+nAlpha t*e.w=(nSrc t a).w:=by
  dsimp only
  have H:horDet (nJ t) 2 (I*4)≠0:=by
    have E:horDet (nJ t) 2 (I*4)= -8*nDen t/nBlack t:=by
      unfold horDet nJ nAlpha nDen nBlack
      have FN:1-t^4≠0:=F
      field_simp [FN]
      ring_nf
      norm_num [Complex.I_sq] <;>ring
    rw [E]
    exact div_ne_zero (mul_ne_zero (by norm_num) D) F
  have S:horLin (nJ t) 2 (I*4) (nMetric t a)=nSrc t a:=by
    unfold nMetric uvHatMetric
    rw [neutral_src]
    exact (hor_solve_iff _ _ _ _ _ F (by norm_num [nJ]) H).mpr rfl
  have H0:=congrArg TripleC.u S
  have H1:=congrArg TripleC.v S
  have H2:=congrArg TripleC.w S
  norm_num [horLin,nJ] at H0 H1 H2
  refine ⟨?_,?_,H2⟩
  · linear_combination H0
  · linear_combination H1
def nVel(t:ℂ)(a:State15)(d:TripleC):State15:=
  ![-t*d.u,-t*d.v,-t*d.w,(-2*a 3-a 4)/t,
    ((nAlpha t-4)*a 4+(16/nBlack t-t^2/nBlack t*(4/nBlack t+16))*a 3+(d.u+d.w)/2)/t,
    (-2*a 5-a 6)/t,((nAlpha t-4)*a 6+(4/nBlack t-t^2/nBlack t*(4/nBlack t+16))*a 5)/t,
    (-2*a 7-a 8)/t,((nAlpha t-4)*a 8+(4/nBlack t-t^2/nBlack t*(4/nBlack t+16))*a 7)/t,
    -(a 10)/t,((nAlpha t-6)*a 10-t^2/nBlack t*(4/nBlack t+16)*a 9)/t,
    -(a 12)/t,((nAlpha t-6)*a 12-t^2/nBlack t*(4/nBlack t+16)*a 11)/t,
    -(a 14)/t,((nAlpha t-6)*a 14-t^2/nBlack t*(4/nBlack t+16)*a 13)/t]
theorem neutral_vel_row(t:ℂ)(tn:t≠0)(a:State15)(d:TripleC)(i:Fin 15):
    uvHatWithD (nJ t) t 2 4 a d i/t=nVel t a d i:=by
  fin_cases i <;>norm_num [uvHatWithD,nJ,nVel,stateFields,uvHatBAccel,uvHatBForce,uvHatXAccel,uvHatXForce,
    uvUForce,uvHatQForce,uvHatQAccel,uvFreq,projectC,Fin.sum_univ_three] <;>field_simp [tn] <;>ring
theorem neutral_field_velocity{y:ℝ→State15}{t:ℝ}(tp:0<t)
    (H:HasDerivAt y ((t⁻¹:ℝ) • nRHS (t:ℂ) (y t)) t):
    HasDerivAt y (nVel (t:ℂ) (y t) (nMetric (t:ℂ) (y t))) t:=by
  apply H.congr_deriv
  funext i
  simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv,inv_mul_eq_div,nRHS]
  exact neutral_vel_row _ (ofReal_ne_zero.mpr tp.ne') _ _ i
def nZ(t:ℂ)(a:State15):ℂ:=
  16*nBlack t*a 0-16*I*a 1+4*a 2+(32*t^6-120*t^2)*a 3
def nZpart(t:ℂ)(a:State15):ℂ:=
  -64*t^3*a 0+(192*t^5-240*t)*a 3
def nZ1(t:ℂ)(a:State15):ℂ:=
  -32*t^3*a 0+(32*I*t^3*a 1-8*t^3*a 2)/nBlack t+8*t*nDen t*(2*a 3+a 4)
def nZ1part(t:ℂ)(a:State15):ℂ:=
  -96*t^2*a 0+(96*I*t^2*a 1-24*t^2*a 2)/nBlack t+
  (32*I*t^3*a 1-8*t^3*a 2)*(4*t^3)/(nBlack t)^2+8*(15-20*t^4)*(2*a 3+a 4)
def nAA(t:ℂ):ℂ:=-(nBlack t)^2*nDen t/4
def nBB(t:ℂ):ℂ:=nBlack t*(28*t^8-29*t^4+45)/(4*t)
def nCC(t:ℂ):ℂ:=3+16*nBlack t*(3-t^4-t^6)+24-16*t^4
theorem actual_neutral_sound_first(t:ℂ)(tn:t≠0)(F:nBlack t≠0)(D:nDen t≠0)(a:State15):
    nZpart t a+nZ t (nVel t a (nMetric t a))=nZ1 t a:=by
  obtain ⟨H0,H1,H2⟩:=neutral_constraint t F D a
  simp only [nSrc] at H0 H1
  unfold nZpart nZ nVel nZ1
  norm_num
  have FN:1-t^4≠0:=F
  unfold nBlack nDen at *
  linear_combination (norm:=skip) 2*t*H0-4*I*t*(1-t^4)*H1
  field_simp [tn,FN]
  ring_nf
  simp [I_sq] <;>ring
set_option maxHeartbeats 600000 in
theorem actual_neutral_sound_second(t:ℂ)(tn:t≠0)(F:nBlack t≠0)(D:nDen t≠0)(a:State15):
    nAA t*(nZ1part t a+nZ1 t (nVel t a (nMetric t a)))+
      nBB t*nZ1 t a+nCC t*nZ t a=0:=by
  obtain ⟨H0,H1,H2⟩:=neutral_constraint t F D a
  simp only [nSrc,nAlpha] at H1 H2
  unfold nAA nBB nCC nZ1part nZ1 nZ nVel
  norm_num
  have FN:1-t^4≠0:=F
  unfold nAlpha nDen nBlack at *
  linear_combination (norm:=skip) (-4*I*t^4*(1-t^4)^2*(15-4*t^4))*H1+
    ((1-t^4)^2*(15-4*t^4)*(4*t^4-5)/2)*H2
  field_simp [tn,FN]
  ring_nf
  simp [I_sq] <;>ring
#print axioms actual_neutral_sound_first
#print axioms actual_neutral_sound_second
end AdS5CFT4.Gauge.STULongDual

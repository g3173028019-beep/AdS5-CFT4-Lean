import AdS5CFT4.Gauge.STULongFuchsConstraints
/-! Exact regularized accelerations x² φ''/E for all physical
sigma fields. No electric or metric-scalar mixing is discarded.
The physical indicial terms become ordinary coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def horFreq(J:HorCoeff)(x:ℂ)(F:FourierFields):ℂ:=J.D*(F.s^2/J.A+x*F.k^2/J.C)
def horBForce(J:HorCoeff)(x:ℂ)(F:FourierFields):ℂ:=∑i:N,(horUForce J F i/3-horQForce J x F i/6)
def horXForce(J:HorCoeff)(x:ℂ)(F:FourierFields)(i:N):ℂ:=projectC (fun j=>horUForce J F j+horQForce J x F j) i
def horBAccel(J:HorCoeff)(x:ℂ)(F:FourierFields)(d:TripleC):ℂ:=
  x*J.D*horBForce J x F+horFreq J x F*F.b.val-J.ell*F.b.dr-x*J.Bp*(d.u+x*d.w)/2
def horXAccel(J:HorCoeff)(x:ℂ)(F:FourierFields)(d:TripleC)(i:N):ℂ:=
  x*J.D*horXForce J x F i+horFreq J x F*(F.x i).val-J.ell*(F.x i).dr-x*J.xp i*(d.u+x*d.w)/2
def horQAccel(J:HorCoeff)(x:ℂ)(F:FourierFields)(i:N):ℂ:=
  horFreq J x F*(F.q i).val-J.ellq i*(F.q i).dr-x*J.D*J.q i*
    (F.s*F.v.val/(J.A*J.C)+mom F/J.C*((F.t.val+x*F.z.val)/2-4*F.b.val+2*(F.x i).val-x*F.z.val))
theorem true_hor_bacc(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k:ℂ)(hx:x≠0)(a:State15)(d:TripleC):
    horBAccel (horFromStatic M B P L Lq x) x (stateFields s k a) (horScaleD x d)=
      x^2*bAccelPoint M P (stateFields s k (horToStatic x a)) d L:=by
  norm_num [horBAccel,horBForce,horFreq,horUForce,horQForce,horFromStatic,horScaleD,bAccelPoint,bForcePoint,
    axForcePoint,uForcePoint,mom,freqPoint,stateFields,horToStatic,Fin.sum_univ_three] <;>
    field_simp [hx,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem true_hor_xacc(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k:ℂ)(hx:x≠0)(a:State15)(d:TripleC)(i:N):
    horXAccel (horFromStatic M B P L Lq x) x (stateFields s k a) (horScaleD x d) i=
      x^2*xAccelPoint M P (stateFields s k (horToStatic x a)) d L i:=by
  fin_cases i <;> norm_num [horXAccel,horXForce,horFreq,horUForce,horQForce,horFromStatic,horScaleD,
    xAccelPoint,xForcePoint,projectC,axForcePoint,uForcePoint,mom,freqPoint,stateFields,horToStatic,Fin.sum_univ_three] <;>
    field_simp [hx,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem true_hor_qacc(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k:ℂ)(hx:x≠0)(a:State15)(i:N):
    horQAccel (horFromStatic M B P L Lq x) x (stateFields s k a) i=
      x^2*axAccelPoint M P (stateFields s k (horToStatic x a)) (Lq i) i:=by
  fin_cases i <;>norm_num [horQAccel,horFreq,horFromStatic,axAccelPoint,mom,freqPoint,stateFields,horToStatic] <;>
    field_simp [hx,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
#print axioms true_hor_bacc
#print axioms true_hor_xacc
#print axioms true_hor_qacc
end AdS5CFT4.Gauge.STULongDual

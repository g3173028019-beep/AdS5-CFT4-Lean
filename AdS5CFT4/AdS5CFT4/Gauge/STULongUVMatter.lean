import AdS5CFT4.Gauge.STULongUVSource
/-! All six literal inverse-radius matter accelerations,
r² φ'', including the full unequal-charge metric mixing. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def uvFreq(J:HorCoeff)(t:ℂ)(F:FourierFields):ℂ:=t^2*J.D*(F.s^2/J.A+F.k^2/J.C)
def uvBForce(J:HorCoeff)(t:ℂ)(F:FourierFields):ℂ:=∑i:N,(uvUForce J F i/3-t^6*uvQForce J F i/6)
def uvXForce(J:HorCoeff)(t:ℂ)(F:FourierFields)(i:N):ℂ:=projectC (fun j=>uvUForce J F j+t^6*uvQForce J F j) i
def uvBAccel(J:HorCoeff)(t:ℂ)(F:FourierFields)(d:TripleC):ℂ:=
  J.D*uvBForce J t F+uvFreq J t F*F.b.val-J.ell*F.b.dr-J.Bp*(d.u+d.w)/2
def uvXAccel(J:HorCoeff)(t:ℂ)(F:FourierFields)(d:TripleC)(i:N):ℂ:=
  J.D*uvXForce J t F i+uvFreq J t F*(F.x i).val-J.ell*(F.x i).dr-J.xp i*(d.u+d.w)/2
def uvQAccel(J:HorCoeff)(t:ℂ)(F:FourierFields)(i:N):ℂ:=
  uvFreq J t F*(F.q i).val-J.ellq i*(F.q i).dr-t^2*J.D*J.q i*
    (F.s*F.v.val/(J.A*J.C)+mom F/J.C*((F.t.val+F.z.val)/2-4*F.b.val+2*(F.x i).val-F.z.val))
theorem true_uv_bacc(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k:ℂ)(tn:t≠0)(a:State15)(d:TripleC):
    uvBAccel (uvFromStatic M B P L Lq t) t (stateFields s k a) (uvScaleD t d)=
      bAccelPoint M P (stateFields s k (uvToStatic t a)) d L/t^2:=by
  norm_num [uvBAccel,uvBForce,uvFreq,uvUForce,uvQForce,uvFromStatic,uvScaleD,bAccelPoint,bForcePoint,
    axForcePoint,uForcePoint,mom,freqPoint,stateFields,uvToStatic,Fin.sum_univ_three] <;>
    field_simp [tn,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem true_uv_xacc(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k:ℂ)(tn:t≠0)(a:State15)(d:TripleC)(i:N):
    uvXAccel (uvFromStatic M B P L Lq t) t (stateFields s k a) (uvScaleD t d) i=
      xAccelPoint M P (stateFields s k (uvToStatic t a)) d L i/t^2:=by
  fin_cases i <;> norm_num [uvXAccel,uvXForce,uvFreq,uvUForce,uvQForce,uvFromStatic,uvScaleD,
    xAccelPoint,xForcePoint,projectC,axForcePoint,uForcePoint,mom,freqPoint,stateFields,uvToStatic,Fin.sum_univ_three] <;>
    field_simp [tn,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem true_uv_qacc(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k:ℂ)(tn:t≠0)(a:State15)(i:N):
    uvQAccel (uvFromStatic M B P L Lq t) t (stateFields s k a) i=
      axAccelPoint M P (stateFields s k (uvToStatic t a)) (Lq i) i/t^2:=by
  fin_cases i <;>norm_num [uvQAccel,uvFreq,uvFromStatic,axAccelPoint,mom,freqPoint,stateFields,uvToStatic] <;>
    field_simp [tn,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
#print axioms true_uv_bacc
#print axioms true_uv_xacc
#print axioms true_uv_qacc
end AdS5CFT4.Gauge.STULongDual

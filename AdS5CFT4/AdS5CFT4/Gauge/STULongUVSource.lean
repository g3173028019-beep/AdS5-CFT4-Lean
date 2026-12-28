import AdS5CFT4.Gauge.STULongUVScale
/-! Literal compactified Cramer source, including all
finite-charge perturbation terms. Distinct powers t²,t⁴,t⁶
exhibit the physical near-boundary suppression rather than
assuming a decoupled AdS indicial equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def uvUForce(J:HorCoeff)(F:FourierFields)(i:N):ℂ:=J.U0 i*(-4*F.b.val-(F.x i).val)
def uvQForce(J:HorCoeff)(F:FourierFields)(i:N):ℂ:=
  J.Y0 i/J.C*(2*J.q i*mom F*(F.q i).val+J.q i^2*(-4*F.b.val+2*(F.x i).val-F.z.val))
def uvSource(J:HorCoeff)(t:ℂ)(F:FourierFields):TripleC where
  u:=12*J.Bp*F.s*F.b.val+(∑i:N,J.xp i*F.s*(F.x i).val)+
    J.α*mom F/J.C*F.v.val-(J.α-J.γ)*F.s*F.z.val/2
  v:=12*J.Bp*mom F*F.b.val+(∑i:N,J.xp i*mom F*(F.x i).val)+
    t^4*(∑i:N,J.Y0 i*J.q i*(F.q i).dr)-J.γ*F.s/J.A*F.v.val-(J.γ-J.α)*mom F*F.t.val/2
  w:=24*J.Bp*F.b.dr+2*(∑i:N,J.xp i*(F.x i).dr)+
    2*J.D*(∑i:N,uvUForce J F i)-t^6*J.D*(∑i:N,uvQForce J F i)+
    2*t^2*J.D*(F.s^2*F.z.val/J.A-(mom F)^2*F.t.val/J.C-
      2*F.s*mom F*F.v.val/(J.A*J.C))
theorem true_uv_source(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k:ℂ)(tn:t≠0)(a:State15):
    uvSource (uvFromStatic M B P L Lq t) t (stateFields s k a)=
      uvScaleR t (rhsCon M B P (stateFields s k (uvToStatic t a))):=by
  apply triple_ext
  · norm_num [uvSource,uvFromStatic,uvScaleR,rhsCon,matRt,j1,fGrad,mom,Fin.sum_univ_three,
      stateFields,uvToStatic,Complex.real_smul] <;>
    field_simp [tn,ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
  · norm_num [uvSource,uvFromStatic,uvScaleR,rhsCon,matRz,j1,fGrad,mom,Fin.sum_univ_three,
      stateFields,uvToStatic,Complex.real_smul] <;>
    field_simp [tn,ofReal_ne_zero.mpr M.Apos.ne'] <;>ring
  · norm_num [uvSource,uvFromStatic,uvScaleR,uvUForce,uvQForce,rhsCon,matH,matU,matQ,
      axionChargeSquare,j1,fGrad,mom,Fin.sum_univ_three,stateFields,uvToStatic,Complex.real_smul] <;>
    field_simp [tn,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
def uvMetric(J:HorCoeff)(t s k:ℂ)(a:State15):TripleC:=
  horSolve J s (Complex.I*k) (uvSource J t (stateFields s k a))
theorem true_uv_metric(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k:ℂ)(tn:t≠0)
    (nd:conDet M B s (Complex.I*k)≠0)(a:State15):
    uvMetric (uvFromStatic M B P L Lq t) t s k a=
      uvScaleD t (metricAtState M B P s k (uvToStatic t a)):=by
  unfold uvMetric metricAtState
  rw [true_uv_source _ _ _ _ _ _ _ _ tn]
  exact uv_solve_actual M B P L Lq t s (Complex.I*k) tn nd _
#print axioms true_uv_source
#print axioms true_uv_metric
end AdS5CFT4.Gauge.STULongDual

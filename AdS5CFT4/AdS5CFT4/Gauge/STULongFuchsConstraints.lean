import AdS5CFT4.Gauge.STULongFuchsCoefficients
/-! True regularized source numerators for the three original
radial Einstein constraints. Every matter source is retained,
including electric dual axion and pressure perturbations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def horUForce(J:HorCoeff)(F:FourierFields)(i:N):ℂ:=J.U0 i*(-4*F.b.val-(F.x i).val)
def horQForce(J:HorCoeff)(x:ℂ)(F:FourierFields)(i:N):ℂ:=
  J.Y0 i/J.C*(2*J.q i*mom F*(F.q i).val+J.q i^2*(-4*F.b.val+2*(F.x i).val-x*F.z.val))
def horSource(J:HorCoeff)(x:ℂ)(F:FourierFields):TripleC where
  u:=12*J.Bp*F.s*F.b.val+(∑i:N,J.xp i*F.s*(F.x i).val)+
    J.α*mom F/J.C*F.v.val-(J.α-x*J.γ)*F.s*F.z.val/2
  v:=x*(12*J.Bp*mom F*F.b.val+(∑i:N,J.xp i*mom F*(F.x i).val))+
    (∑i:N,J.Y0 i*J.q i*(F.q i).dr)-x*J.γ*F.s/J.A*F.v.val-(x*J.γ-J.α)*mom F*F.t.val/2
  w:=24*J.Bp*F.b.dr+2*(∑i:N,J.xp i*(F.x i).dr)+
    2*J.D*(∑i:N,horUForce J F i)-J.D*(∑i:N,horQForce J x F i)+
    2*J.D*(F.s^2*F.z.val/J.A-(mom F)^2*F.t.val/J.C-
      2*F.s*mom F*F.v.val/(J.A*J.C))
theorem true_hor_source(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k:ℂ)(hx:x≠0)(a:State15):
    horSource (horFromStatic M B P L Lq x) x (stateFields s k a)=
      horScaleR x (rhsCon M B P (stateFields s k (horToStatic x a))):=by
  apply triple_ext
  · norm_num [horSource,horFromStatic,horScaleR,rhsCon,matRt,j1,fGrad,mom,Fin.sum_univ_three,
      stateFields,horToStatic,Complex.real_smul] <;>ring
  · norm_num [horSource,horFromStatic,horScaleR,rhsCon,matRz,j1,fGrad,mom,Fin.sum_univ_three,
      stateFields,horToStatic,Complex.real_smul] <;>
      field_simp [hx,ofReal_ne_zero.mpr M.Apos.ne'] <;>ring
  · norm_num [horSource,horFromStatic,horScaleR,horUForce,horQForce,rhsCon,matH,matU,matQ,
      axionChargeSquare,j1,fGrad,mom,Fin.sum_univ_three,stateFields,horToStatic,Complex.real_smul] <;>
      field_simp [hx,ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
def horMetric(J:HorCoeff)(x s k:ℂ)(a:State15):TripleC:=
  horSolve J s (Complex.I*k) (horSource J x (stateFields s k a))
theorem true_hor_metric(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(x s k:ℂ)(hx:x≠0)
    (nd:conDet M B s (Complex.I*k)≠0)(a:State15):
    horMetric (horFromStatic M B P L Lq x) x s k a=
      horScaleD x (metricAtState M B P s k (horToStatic x a)):=by
  unfold horMetric metricAtState
  rw [true_hor_source _ _ _ _ _ _ _ _ hx]
  exact hor_solve_actual M B P L Lq x s (Complex.I*k) hx nd _
#print axioms true_hor_source
#print axioms true_hor_metric
end AdS5CFT4.Gauge.STULongDual

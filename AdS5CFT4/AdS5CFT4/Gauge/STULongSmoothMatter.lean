import AdS5CFT4.Gauge.STULongSmoothState
/-! The actual full fifteen-component state RHS is C¹
on the nonexceptional exterior. Real differentiation of complex
functions uses smooth algebra inverse (division is multiplication
by inverse), not a false complex differentiability of r. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem state_slope_smooth(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(L:ℝ→ℝ)(Lq:N→ℝ→ℝ)(s k:ℂ)(r:ℝ)(a:State15)
    (H:SmoothData M B P L Lq r)(hn:conDet (M r) (B r) s (Complex.I*k)≠0):
    ContDiffAt ℝ 1 (stateSlope M B P L Lq s k) (r,a):=by
  let d:=slopeMetric M B P s k
  have DS:=metric_slope_smooth M B P L Lq s k r a H hn
  have DU:ContDiffAt ℝ 1 (fun x=>(d x).u) (r,a):=DS.1
  have DZ:ContDiffAt ℝ 1 (fun x=>(d x).w) (r,a):=DS.2.2
  have A:=actual_ofReal_at (a:=a) H.A
  have C:=actual_ofReal_at (a:=a) H.C
  have D:=actual_ofReal_at (a:=a) H.D
  have bp:=actual_ofReal_at (a:=a) H.b
  have xp (i:N):=actual_ofReal_at (a:=a) (H.x i)
  have q (i:N):=actual_ofReal_at (a:=a) (H.q i)
  have Y0 (i:N):=actual_ofReal_at (a:=a) (H.Y i)
  have U0 (i:N):=actual_ofReal_at (a:=a) (H.U i)
  have ell:=actual_ofReal_at (a:=a) H.ell
  have ellq (i:N):=actual_ofReal_at (a:=a) (H.ellq i)
  have posA:((M r).A:ℂ)≠0:=ofReal_ne_zero.mpr (M r).Apos.ne'
  have posC:((M r).C:ℂ)≠0:=ofReal_ne_zero.mpr (M r).Cpos.ne'
  have posAC:((M r).A:ℂ)*((M r).C:ℂ)≠0:=mul_ne_zero posA posC
  have state (i:Fin 15):ContDiffAt ℝ 1 (fun x:IVPDomain=>x.2 i) (r,a):=by fun_prop
  have B0:ContDiffAt ℝ 1 (fun x:IVPDomain=>bAccelPoint (M x.1) (P x.1) (stateFields s k x.2) (d x) (L x.1)) (r,a):=by
    unfold bAccelPoint bForcePoint axForcePoint uForcePoint freqPoint mom stateFields
    norm_num [Fin.sum_univ_three,Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv]
    fun_prop (disch:=first | exact posA | exact posC | exact posAC)
  have X0 (i:N):ContDiffAt ℝ 1 (fun x:IVPDomain=>xAccelPoint (M x.1) (P x.1) (stateFields s k x.2) (d x) (L x.1) i) (r,a):=by
    fin_cases i <;>
      unfold xAccelPoint xForcePoint projectC axForcePoint uForcePoint freqPoint mom stateFields <;>
      norm_num [Fin.sum_univ_three,Complex.real_smul] <;>
      push_cast <;>simp only [div_eq_mul_inv] <;>
      fun_prop (disch:=first | exact posA | exact posC | exact posAC)
  have Q0 (i:N):ContDiffAt ℝ 1 (fun x:IVPDomain=>axAccelPoint (M x.1) (P x.1) (stateFields s k x.2) (Lq i x.1) i) (r,a):=by
    fin_cases i <;>unfold axAccelPoint freqPoint mom stateFields <;>norm_num <;>
      push_cast <;>simp only [div_eq_mul_inv] <;>
      fun_prop (disch:=first | exact posA | exact posC | exact posAC)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact DS.1
  · exact DS.2.1
  · exact DS.2.2
  · exact state 4
  · exact B0
  · exact state 6
  · exact X0 0
  · exact state 8
  · exact X0 1
  · exact state 10
  · exact Q0 0
  · exact state 12
  · exact Q0 1
  · exact state 14
  · exact Q0 2
#print axioms state_slope_smooth
end AdS5CFT4.Gauge.STULongDual

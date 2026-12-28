import AdS5CFT4.Moduli.RGDiskSchrOperator
import AdS5CFT4.Moduli.RGDiskGapRayleigh
/-! The Liouville transform acts isometrically on the true finite-wall
TT radial norm. Positivity of the original physical measure plus the
conformal potential excludes subthreshold eigenvalues at the quadratic
form level, independently of the translated trial used for sharpness. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Set Filter MeasureTheory
open scoped Topology Interval
theorem actual_norm {L a b c:ℝ} {h ψ:ℝ→ℝ}
    (lp:0<L)(ap:0<a)(bp:0<b)(bc:b≤c)(hc:Continuous h)
    (mode:∀z∈Icc b c,Y L a h z=ψmode L a ψ z):
    (∫u in uc L a c..uc L a b,exp (2*A L a u)*h u^2) =
      ∫z in b..c,ψ z^2:=by
  have pos:∀z∈uIcc b c,0<z:=by
    rw [uIcc_of_le bc];intro z hz;exact bp.trans_le hz.1
  have d:∀z∈uIcc b c,HasDerivAt (uc L a) (-exp (AC L a z)) z:=
    fun z hz=>conformal_lapse lp ap (pos z hz)
  have D:ContinuousOn (fun z=> -exp (AC L a z)) (uIcc b c):=
    fun z hz=>((AC_jet lp ap (pos z hz)).exp.neg.continuousAt).continuousWithinAt
  have H:ContinuousOn (fun u=>exp (2*A L a u)*h u^2) ((uc L a) '' uIcc b c):=by
    intro u hu
    obtain ⟨z,zmem,rfl⟩:=hu
    exact (((((A_jet (a:=a) lp (uc_positive lp ap (pos z zmem))).const_mul 2).exp.continuousAt).mul
      ((hc.continuousAt (x:=uc L a z)).pow 2))).continuousWithinAt
  have changev:=intervalIntegral.integral_comp_mul_deriv' d D H
  rw [intervalIntegral.integral_symm (a:=uc L a b) (b:=uc L a c),←changev,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro z hz
  have zp:=pos z hz
  have zm:z∈Icc b c:=by simpa only [uIcc_of_le bc] using hz
  have m:=mode z zm
  unfold Y ψmode Ψweight at m
  simp only [Function.comp_apply]
  rw [conformal_A lp ap zp,m]
  rw [mul_pow,←exp_nat_mul]
  norm_num
  have e:exp (2*AC L a z)*exp (-(2*(3/2*AC L a z)))*exp (AC L a z)=1:=by
    rw [←exp_add,←exp_add,show 2*AC L a z+ -(2*(3/2*AC L a z))+AC L a z=0 by ring,exp_zero]
  linear_combination ψ z^2*e
theorem arbitrary_form_bound {L a b c:ℝ}{ψ d:ℝ→ℝ}(lp:0<L)(ap:0<a)(bp:0<b)(bc:b≤c)
    (pc:Continuous ψ)(dc:Continuous d):
    k L a^2*(∫z in b..c,ψ z^2)≤
      ∫z in b..c,d z^2+schrodinger L a z*ψ z^2:=by
  have K:ContinuousOn (schrodinger L a) (Icc b c):=by
    have H:=schrodinger_cont (R:=b) (B:=c-b) lp ap bp (sub_nonneg.mpr bc)
    simpa only [add_comm b,sub_add_cancel] using H
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on bc
  · exact ((pc.pow 2).const_mul _).intervalIntegrable _ _
  · exact ((dc.pow 2).continuousOn.add (K.mul (pc.pow 2).continuousOn)).intervalIntegrable_of_Icc bc
  · intro z hz
    have q:=mul_le_mul_of_nonneg_right (strict_gap lp ap (bp.trans_le hz.1)).le (sq_nonneg (ψ z))
    linarith [sq_nonneg (d z)]
#print axioms actual_norm
#print axioms arbitrary_form_bound
end AdS5CFT4.Moduli.RGWall.Disk.CB

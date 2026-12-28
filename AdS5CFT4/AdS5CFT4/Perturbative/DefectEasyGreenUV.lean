import AdS5CFT4.Perturbative.DefectEasyGreenKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Genuine selected coincidence subtraction in the
Euclidean tangential radial momentum. The full conserved
angular Fourier factor is 4π/(2π)^3 in three dimensions;
below we retain the radial p²dp measure before that common
factor. This is the *single* k=3 easy scalar's inverse,
not a sum of all physical one-loop diagrams or a DR result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Real Filter MeasureTheory Set
open scoped Topology Interval

theorem diagonal_product(x:ℝ)(X:0 < x):
    regular x*decaying x=1-1/x^2+exp (-2*x)*(1+1/x)^2:=by
  calc
    regular x*decaying x = (exp x*exp (-x))*((1-1/x)*(1+1/x))+
        exp (-x)*exp (-x)*(1+1/x)^2 := by
      unfold regular decaying mode
      norm_num
      ring
    _=_:=by
      rw [←exp_add,add_neg_cancel,exp_zero,←exp_add,show -x+ -x= -2*x by ring]
      field_simp [X.ne']
      <;>ring

theorem coincidence(p z:ℝ)(P:0 < p)(Z:0 < z):
    easyGreen p z z=(1-1/(p*z)^2+exp (-2*p*z)*(1+1/(p*z))^2)/(2*p):=by
  rw [left_read _ _ _ le_rfl,leftG,diagonal_product (p*z) (mul_pos P Z)]
  rw [show -2*(p*z)= -2*p*z by ring]

def dimDensity(x:ℝ):ℝ:=x*regular x*decaying x/2
def uvTail(x:ℝ):ℝ:=exp (-2*x)*(x/2+1+1/(2*x))

theorem density_split(x:ℝ)(X:0 < x):dimDensity x=x/2-1/(2*x)+uvTail x:=by
  unfold dimDensity uvTail
  rw [mul_assoc,diagonal_product x X]
  field_simp [X.ne']
  <;>ring

theorem actual_radial_scale(p z:ℝ)(Z:z≠0):
    p^2*easyGreen p z z=dimDensity (p*z)/z:=by
  rw [left_read _ _ _ le_rfl]
  unfold leftG dimDensity
  by_cases P:p=0
  · simp [P]
  field_simp [P,Z]
  <;>ring

theorem uv_positive(x:ℝ)(X:1<x):0≤uvTail x:=by unfold uvTail;positivity

theorem tail_abs_integrable:IntegrableOn uvTail (Ioi (1:ℝ)):=by
  have P:IntegrableOn (fun x:ℝ=>x*exp (-2*x)) (Ioi 0):=by
    simpa [Real.rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=2)
        (by norm_num) (by norm_num) (by norm_num))
  have E:IntegrableOn (fun x:ℝ=>exp (-2*x)) (Ioi 1):=
    integrableOn_exp_mul_Ioi (a:= -2) (by norm_num) 1
  have B:IntegrableOn (fun x:ℝ=>exp (-2*x)*(x/2+3/2)) (Ioi 1):=by
    have T:=((P.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul (1/2:ℝ)).add (E.const_mul (3/2:ℝ))
    have Q:(fun x:ℝ=>exp (-2*x)*(x/2+3/2))=
        ((fun x:ℝ=>1/2*(x*exp (-2*x)))+(fun x:ℝ=>3/2*exp (-2*x))):=by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [Q]
    exact T
  apply B.mono' (by unfold uvTail;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  rw [Real.norm_eq_abs,abs_of_nonneg (uv_positive x X)]
  unfold uvTail
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have X1:1<x:=X
  have P0:0<x:=by linarith
  have I:1/(2*x)≤1/2:=(div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by norm_num)).2 (by linarith)
  linarith

theorem cutoff_radial(z R:ℝ)(Z:0 < z)(H:1≤R):
    (∫ p in 1/z..R/z,p^2*easyGreen p z z)=
    ((R^2-1)/4-log R/2+(∫ x in 1..R,uvTail x))/z^2:=by
  have S:(fun p=>p^2*easyGreen p z z)=fun p=>dimDensity (z*p)/z:=by
    funext p;rw [actual_radial_scale p z Z.ne',mul_comm p z]
  rw [S,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_left (dimDensity) Z.ne']
  simp only [smul_eq_mul]
  have L:z*(1/z)=1:=by field_simp
  have U:z*(R/z)=R:=by field_simp
  rw [L,U]
  have E:(∫ x in 1..R,dimDensity x)=∫ x in 1..R,x/2-1/(2*x)+uvTail x:=by
    apply intervalIntegral.integral_congr
    intro x X
    rw [uIcc_of_le H] at X
    exact density_split x (by linarith [X.1])
  rw [E]
  have Pos(x:ℝ)(X:x∈uIcc 1 R):0<x:=by rw [uIcc_of_le H] at X;linarith [X.1]
  have F:Continuous (fun x:ℝ=>2*x):=by fun_prop
  have V:ContinuousOn (fun x:ℝ=>1/(2*x)) (uIcc 1 R):=
    continuousOn_const.div F.continuousOn (fun x X=>mul_ne_zero (show (2:ℝ)≠0 by norm_num) (Pos x X).ne')
  have C:Continuous (fun x:ℝ=>x/2):=by fun_prop
  have A:IntervalIntegrable (fun x:ℝ=>x/2-1/(2*x)) volume 1 R:=
    (C.continuousOn.sub V).intervalIntegrable
  have Ex:Continuous (fun x:ℝ=>exp (-2*x)):=by fun_prop
  have B:IntervalIntegrable uvTail volume 1 R:=
    (Ex.continuousOn.mul ((C.continuousOn.add continuousOn_const).add V)).intervalIntegrable
  have D(x:ℝ)(X:x∈uIcc 1 R):HasDerivAt (fun x:ℝ=>x^2/4-log x/2)
      (x/2-1/(2*x)) x:=by
    have E:=(((hasDerivAt_id x).pow 2).div_const 4).sub ((hasDerivAt_log (Pos x X).ne').div_const 2)
    convert E using 1
    · rfl
    · change x/2-1/(2*x)=(2*x^(2-1)*1)/4-x⁻¹/2
      field_simp [(Pos x X).ne']
      <;>ring
  rw [intervalIntegral.integral_add A B,intervalIntegral.integral_eq_sub_of_hasDerivAt D A]
  simp only [log_one,one_pow,zero_div,sub_zero]
  field_simp [Z.ne']
  <;>ring

theorem subtracted_cutoff_limit(z:ℝ)(Z:0 < z):
    Tendsto (fun R:ℝ=>(∫ p in 1/z..R/z,p^2*easyGreen p z z)-
        ((R^2-1)/4-log R/2)/z^2) atTop
      (𝓝 ((∫ x in Ioi 1,uvTail x)/z^2)):=by
  have T:=(intervalIntegral_tendsto_integral_Ioi 1 tail_abs_integrable tendsto_id).div_const (z^2)
  apply T.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R H
  rw [cutoff_radial z R Z H]
  dsimp only [id]
  ring

#print axioms coincidence
#print axioms tail_abs_integrable
#print axioms subtracted_cutoff_limit
end AdS5CFT4.Perturbative.DefectEasy

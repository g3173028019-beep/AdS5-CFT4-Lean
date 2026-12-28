import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open Real Set Filter MeasureTheory
open scoped Topology

def heatGauss(x:ℝ):ℝ:=x^4*exp (-x^2)
def heatKernel(v a x:ℝ):ℝ:=heatGauss x*(sqrt (1-(a*x/(2*v))^2))^3
lemma heat_gauss_integrable:IntegrableOn heatGauss (Ioi (0:ℝ)):=by
 have H:=integrableOn_rpow_mul_exp_neg_mul_sq (b:=1) (s:=4) (by norm_num) (by norm_num)
 have E(x:ℝ):x^(4:ℝ)=x^4:=by simpa using Real.rpow_natCast x 4
 change IntegrableOn (fun x:ℝ=>x^4*exp (-x^2)) (Ioi (0:ℝ))
 simpa only [E,neg_one_mul] using H
lemma heat_gauss_moment:(∫x in Ioi (0:ℝ),heatGauss x)=3*sqrt π/8:=by
 have H:=integral_rpow_mul_exp_neg_rpow (p:=2) (q:=4) (by norm_num) (by norm_num)
 have E4(x:ℝ):x^(4:ℝ)=x^4:=by simpa using Real.rpow_natCast x 4
 have E2(x:ℝ):x^(2:ℝ)=x^2:=Real.rpow_two x
 simp_rw [E4,E2] at H
 have G3:Gamma (3/2)=sqrt π/2:=by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
 have G5:Gamma (5/2)=3*sqrt π/4:=by
  rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),G3];ring
 rw [show ((4:ℝ)+1)/2=5/2 by norm_num,G5] at H
 unfold heatGauss
 rw [H];ring
theorem heat_moment_limit(v:ℝ):Tendsto (fun a=>∫x in Ioi (0:ℝ),heatKernel v a x) (𝓝[>]0) (𝓝 (3*sqrt π/8)):=by
 have J:=tendsto_integral_filter_of_dominated_convergence
  (μ:=volume.restrict (Ioi (0:ℝ))) (l:=𝓝[>] (0:ℝ))
  (F:=fun a x=>heatKernel v a x) (f:=heatGauss) heatGauss
  (.of_forall fun a=>(by unfold heatKernel heatGauss;fun_prop : Continuous (heatKernel v a)).aestronglyMeasurable)
  ?_ heat_gauss_integrable ?_
 · rwa [heat_gauss_moment] at J
 · filter_upwards with a
   filter_upwards with x
   have P:0≤heatGauss x:=by unfold heatGauss;positivity
   have U:sqrt (1-(a*x/(2*v))^2)≤1:=by rw [sqrt_le_one];nlinarith
   rw [Real.norm_eq_abs,abs_of_nonneg (by unfold heatKernel heatGauss;positivity)]
   unfold heatKernel
   exact mul_le_of_le_one_right P (pow_le_one₀ (sqrt_nonneg _) U)
 · filter_upwards with x
   have C:Continuous (fun a=>heatKernel v a x):=by unfold heatKernel;fun_prop
   simpa [heatKernel] using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
#print axioms heat_gauss_moment
#print axioms heat_moment_limit
end AdS5CFT4.Moduli.ShellNeutral

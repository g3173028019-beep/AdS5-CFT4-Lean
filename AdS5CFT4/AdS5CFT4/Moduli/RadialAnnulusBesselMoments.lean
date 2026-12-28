import AdS5CFT4.Moduli.RadialAnnulusVariation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! Actual compact exponential angular integral (unnormalized I₀)
for the BF scalar at nonzero Euclidean momentum. Derivatives
are checked under the true measured integral using a local
uniform bound, not imported formal Bessel differential series. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Set Filter MeasureTheory
open scoped Topology Interval

def besselKernel(j:ℕ)(x θ:ℝ):ℝ:=cos θ^j*exp (x*cos θ)
def besselMoment(j:ℕ)(x:ℝ):ℝ:=∫θ in (0:ℝ)..π,besselKernel j x θ

theorem kernel_x_jet(j:ℕ)(x θ:ℝ):
    HasDerivAt (fun y=>besselKernel j y θ) (besselKernel (j+1) x θ) x:=by
  apply (((hasDerivAt_id' x).mul_const (cos θ)).exp.const_mul (cos θ^j)).congr_deriv
  unfold besselKernel
  rw [pow_succ]
  ring

theorem kernel_cont(j:ℕ)(x:ℝ):Continuous (besselKernel j x):=by unfold besselKernel;fun_prop

theorem kernel_local_bound(j:ℕ)(x y θ:ℝ)(hy:y∈Ioo (x-1) (x+1)):
    ‖besselKernel j y θ‖≤exp (|x|+1):=by
  have ya:|y|≤|x|+1:=by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le x,hy.1],by linarith [le_abs_self x,hy.2]⟩
  have p:y*cos θ≤|x|+1:=calc
    _≤|y*cos θ|:=le_abs_self _
    _=|y| * |cos θ|:=abs_mul _ _
    _≤|y| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    _≤_:=by simpa using ya
  unfold besselKernel
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  have cb:|cos θ|^j≤1:=pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
  calc _≤1*exp (y*cos θ):=mul_le_mul_of_nonneg_right cb (exp_pos _).le
       _≤_:=by rw [one_mul];exact Real.exp_le_exp.mpr p

theorem true_bessel_moment_jet(j:ℕ)(x:ℝ):
    HasDerivAt (besselMoment j) (besselMoment (j+1) x) x:=by
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=π) (μ:=volume) (F:=besselKernel j) (F':=besselKernel (j+1))
    (bound:=fun _=>exp (|x|+1)) (s:=Ioo (x-1) (x+1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (.of_forall fun y=>(kernel_cont j y).aestronglyMeasurable)
    ((kernel_cont j x).intervalIntegrable _ _) (kernel_cont (j+1) x).aestronglyMeasurable
    (ae_of_all _ fun θ _ y hy=>kernel_local_bound (j+1) x y θ hy) intervalIntegrable_const
    (ae_of_all _ fun θ _ y _=>kernel_x_jet j y θ)).2

theorem moment_cont(j:ℕ):Continuous (besselMoment j):=
  continuous_iff_continuousAt.mpr (fun x=>(true_bessel_moment_jet j x).continuousAt)

theorem true_bessel_zero_positive(x:ℝ):0<besselMoment 0 x:=by
  unfold besselMoment
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((kernel_cont 0 x).intervalIntegrable _ _) _ Real.pi_pos
  intro θ _
  simp [besselKernel]
  positivity

theorem angle_ibp_jet(x θ:ℝ):
    HasDerivAt (fun u=>sin u*exp (x*cos u))
      (besselKernel 1 x θ - x*(besselKernel 0 x θ-besselKernel 2 x θ)) θ:=by
  apply ((hasDerivAt_sin θ).fun_mul (((hasDerivAt_cos θ).const_mul x).exp)).congr_deriv
  unfold besselKernel
  norm_num
  linear_combination -x*exp (x*cos θ)*(Real.sin_sq_add_cos_sq θ)

theorem actual_bessel_equation(x:ℝ):
    besselMoment 1 x=x*(besselMoment 0 x-besselMoment 2 x):=by
  have C:Continuous (fun θ=>besselKernel 1 x θ-x*(besselKernel 0 x θ-besselKernel 2 x θ)):=
    (kernel_cont 1 x).sub (((kernel_cont 0 x).sub (kernel_cont 2 x)).const_mul x)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π)
    (fun θ _=>angle_ibp_jet x θ) (C.intervalIntegrable _ _)
  simp only [sin_pi,sin_zero,zero_mul,sub_zero] at H
  have D:Continuous (fun θ=>x*(besselKernel 0 x θ-besselKernel 2 x θ)):=
    ((kernel_cont 0 x).sub (kernel_cont 2 x)).const_mul x
  rw [intervalIntegral.integral_sub ((kernel_cont 1 x).intervalIntegrable 0 π)
    (D.intervalIntegrable 0 π),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((kernel_cont 0 x).intervalIntegrable _ _) ((kernel_cont 2 x).intervalIntegrable _ _)] at H
  unfold besselMoment
  linarith

#print axioms true_bessel_moment_jet
#print axioms true_bessel_zero_positive
#print axioms actual_bessel_equation
end AdS5CFT4.Moduli.RadialAnnulus

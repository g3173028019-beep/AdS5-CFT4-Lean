import AdS5CFT4.Localization.WilsonRotatingLong
/-! Exact dimensionless Pöschl--Teller operator for one transverse
sphere fluctuation on the charged rotating Wilson F1. The actual
potential 1-2 sech² is independently obtained from the metric
quadratic action in WilsonRotatingTransverseMetric. This uses
the classical quadratic conformal-gauge internal channel, not
the whole gauge-fixed string determinant. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

def q(x:ℝ):ℝ:=1-tanh x^2
def potential(x:ℝ):ℝ:=1-2*q x

theorem q_sech(x:ℝ):q x=1/cosh x^2:=by
  unfold q
  rw [tanh_eq_sinh_div_cosh,div_pow]
  have C:cosh x≠0:=(cosh_pos _).ne'
  field_simp [C]
  nlinarith [cosh_sq_sub_sinh_sq x]

theorem tanh_first(x:ℝ):HasDerivAt tanh (q x) x:=by
  have H:HasDerivAt (fun t=>sinh t/cosh t)
    ((cosh x*cosh x-sinh x*sinh x)/(cosh x)^2) x:=
    (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  convert H using 1
  · funext t;rw [tanh_eq_sinh_div_cosh]
  · rw [q_sech]
    congr 1
    nlinarith [cosh_sq_sub_sinh_sq x]
theorem q_first(x:ℝ):HasDerivAt q (-2*tanh x*q x) x:=by
  convert ((tanh_first x).pow 2).const_sub 1 using 1 <;> first | rfl | ring

def scatter(p x:ℝ):ℝ:=p*sin (p*x)+tanh x*cos (p*x)
def scatterD(p x:ℝ):ℝ:=(p^2+q x)*cos (p*x)-p*tanh x*sin (p*x)

theorem sinD(p x:ℝ):HasDerivAt (fun t=>sin (p*t)) (p*cos (p*x)) x:=by
  convert (Real.hasDerivAt_sin (p*x)).comp x ((hasDerivAt_id' x).const_mul p) using 1 <;>
    first | rfl | ring
theorem cosD(p x:ℝ):HasDerivAt (fun t=>cos (p*t)) (-p*sin (p*x)) x:=by
  convert (Real.hasDerivAt_cos (p*x)).comp x ((hasDerivAt_id' x).const_mul p) using 1 <;>
    first | rfl | ring

theorem scatter_first(p x:ℝ):HasDerivAt (scatter p) (scatterD p x) x:=by
  convert ((sinD p x).const_mul p).add ((tanh_first x).mul (cosD p x)) using 1 <;>
    first | rfl | unfold scatterD;ring
theorem scatter_second(p x:ℝ):
    HasDerivAt (scatterD p) ((potential x-(1+p^2))*scatter p x) x:=by
  have A:=((q_first x).const_add (p^2)).mul (cosD p x)
  have B:=((tanh_first x).const_mul p).mul (sinD p x)
  convert A.sub B using 1
  · rfl
  · unfold potential scatter;ring
theorem scatter_equation(p x:ℝ):
    -(deriv (deriv (scatter p)) x)+potential x*scatter p x=(1+p^2)*scatter p x:=by
  rw [show deriv (scatter p)=scatterD p from funext (fun t=>(scatter_first p t).deriv),
    (scatter_second p x).deriv]
  ring
theorem scatter_boundary(p:ℝ):scatter p 0=0 ∧ deriv (scatter p) 0=1+p^2:=by
  simp [scatter,(scatter_first p 0).deriv,scatterD,q,add_comm]

theorem scatter_asymptotic(p:ℝ):
    Tendsto (fun x=>scatter p x-(p*sin (p*x)+cos (p*x))) atTop (𝓝 0):=by
  have H:=tanh_lim (by norm_num:0<(1:ℝ))
  simp only [one_mul] at H
  have T:Tendsto (fun x=>‖tanh x-1‖) atTop (𝓝 0):=by simpa using (H.sub_const 1).norm
  apply squeeze_zero_norm (fun x=>?_) T
  unfold scatter
  rw [show p*sin (p*x)+tanh x*cos (p*x)-(p*sin (p*x)+cos (p*x))=(tanh x-1)*cos (p*x) by ring,norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show ‖cos (p*x)‖≤1 by rw [Real.norm_eq_abs];exact abs_cos_le_one _) (norm_nonneg (tanh x-1))

def decayer(a x:ℝ):ℝ:=(a+tanh x)*exp (-a*x)
def decayerD(a x:ℝ):ℝ:=(q x-a*(a+tanh x))*exp (-a*x)

theorem expD(a x:ℝ):HasDerivAt (fun t=>exp (-a*t)) (-a*exp (-a*x)) x:=by
  convert (Real.hasDerivAt_exp (-a*x)).comp x ((hasDerivAt_id' x).const_mul (-a)) using 1 <;>
    first | rfl | ring
theorem decay_first(a x:ℝ):HasDerivAt (decayer a) (decayerD a x) x:=by
  convert ((tanh_first x).const_add a).mul (expD a x) using 1 <;>
    first | rfl | unfold decayerD;ring
theorem decay_second(a x:ℝ):
    HasDerivAt (decayerD a) ((potential x-(1-a^2))*decayer a x) x:=by
  have H:=((q_first x).sub (((tanh_first x).const_add a).const_mul a)).mul (expD a x)
  convert H using 1
  · rfl
  · unfold potential decayer;simp only [Pi.sub_apply];ring

theorem decay_equation(a x:ℝ):
    -(deriv (deriv (decayer a)) x)+potential x*decayer a x=(1-a^2)*decayer a x:=by
  rw [show deriv (decayer a)=decayerD a from funext (fun t=>(decay_first a t).deriv),
    (decay_second a x).deriv]
  ring
theorem decay_at_boundary(a:ℝ):decayer a 0=a:=by simp [decayer]
theorem decaying_branch_excluded{a:ℝ}(A:0<a):
    ∀c:ℝ,c*decayer a 0=0→c=0:=by
  intro c H
  rw [decay_at_boundary,mul_eq_zero] at H
  exact H.resolve_right A.ne'

#print axioms scatter_equation
#print axioms scatter_asymptotic
#print axioms decay_equation
#print axioms decaying_branch_excluded
end AdS5CFT4.Localization.WilsonRotating

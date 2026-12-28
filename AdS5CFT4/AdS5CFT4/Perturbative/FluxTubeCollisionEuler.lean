import AdS5CFT4.Perturbative.FluxTubeCollisionRemainder

/-! Pull back the actual complex zero-balanced Gauss Euler integral
along the real sigmoid chart. Its genuine normalized Euler period
therefore inherits the finite collision remainder, not an assumed
Gauss connection formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real MeasureTheory Filter Set
open scoped Topology
open AdS5CFT4.SUSY.BetaContour

def arg(L:ℝ):ℝ:=1-exp (-L)
def eulerDensity(a b:ℂ)(L t:ℝ):ℂ:=
    (t:ℂ)^(b-1)*(1-(t:ℂ))^(a-1)*(1-(arg L:ℂ)*(t:ℂ))^(-a)
def eulerPeriod(a b:ℂ)(L:ℝ):ℂ:=∫t in Ioo (0:ℝ) 1,eulerDensity a b L t
def prefactor(a b:ℂ):ℂ:=Complex.Gamma (a+b)/(Complex.Gamma a*Complex.Gamma b)
def gauss(a b:ℂ)(L:ℝ):ℂ:=prefactor a b*eulerPeriod a b L

theorem sigmoid_formula(y:ℝ):sigmoid y=exp y/(1+exp y):=by
  rw [sigmoid_def,exp_neg];field_simp [(exp_pos _).ne',show 1+exp y≠0 by positivity];ring

theorem shifted_denominator(L y:ℝ):
    1-arg L*sigmoid y=(1+exp (y-L))/(1+exp y):=by
  unfold arg
  rw [sigmoid_formula,exp_sub,exp_neg]
  field_simp [(exp_pos L).ne',show 1+exp y≠0 by positivity];ring

theorem ell_reflect(y:ℝ):ell (-y)=ell y-y:=by
  unfold ell
  have E:1+exp (-y)=(1+exp y)/exp y:=by
    rw [exp_neg];field_simp [(exp_pos y).ne'];ring
  rw [E,log_div (by positivity) (exp_pos _).ne',log_exp]

theorem actual_euler_chart(a b:ℂ)(L y:ℝ):
    (sigmoid y*(1-sigmoid y)) • eulerDensity a b L (sigmoid y)=core a b L y:=by
  unfold eulerDensity
  rw [←smul_mul_assoc,cpull]
  have E:1-(arg L:ℂ)*(sigmoid y:ℂ)=((1-arg L*sigmoid y:ℝ):ℂ):=by push_cast;rfl
  have H:0<1-arg L*sigmoid y:=by rw [shifted_denominator];positivity
  rw [E,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr H.ne'),←Complex.ofReal_log H.le,
    shifted_denominator,log_div (by positivity) (by positivity)]
  rw [AdS5CFT4.Perturbative.FluxTube.Heptagon.log_profile,←Complex.exp_add]
  unfold core edge ell
  rw [←Complex.exp_add]
  have R:log (1+exp (-y))=log (1+exp y)-y:=ell_reflect y
  rw [R]
  congr 1
  unfold AdS5CFT4.Perturbative.FluxTube.Heptagon.l
  push_cast;ring

theorem actual_euler_L1 {a b:ℂ}(A:0<a.re)(B:0<b.re)(L:ℝ):
    IntegrableOn (eulerDensity a b L) (Ioo (0:ℝ) 1):=by
  have K:=integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _=> (hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn Set.univ) (eulerDensity a b L)
  rw [Set.image_univ,range_sigmoid,integrableOn_univ] at K
  apply K.mpr
  simp_rw [actual_euler_chart]
  exact actual_core_L1 A B L

theorem actual_euler_integral(a b:ℂ)(L:ℝ):eulerPeriod a b L=∫y:ℝ,core a b L y:=by
  have K:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ) MeasurableSet.univ
    (fun x _=> (hasDerivAt_sigmoid x).hasDerivWithinAt) (sigmoid_strictMono.monotone.monotoneOn Set.univ)
    (eulerDensity a b L)
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at K
  unfold eulerPeriod
  rw [K]
  simp_rw [actual_euler_chart]

theorem actual_gauss_remainder {a b:ℂ}(A:0<a.re)(B:0<b.re):
    Tendsto (fun L:ℝ=>gauss a b L-prefactor a b*(L:ℂ)) atTop
      (𝓝 (prefactor a b*finiteRemainder a b)):=by
  have T:=(actual_subtracted_limit A B).const_mul (prefactor a b)
  simpa only [gauss,actual_euler_integral,mul_sub] using T

#print axioms actual_euler_L1
#print axioms actual_euler_integral
#print axioms actual_gauss_remainder
end AdS5CFT4.Perturbative.FluxTube.Collision

import AdS5CFT4.Perturbative.QSCOmegaExponentialKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact physical Qω spectral integral in exponential
coordinates, including the measured real Jacobian.
The source is the continuous Q wedge density on the
actual compact cut. No branch-cut delta function is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

def OffCut(g:ℝ)(z:ℂ):Prop:=∀y∈cutSegment g,z≠(y:ℂ)
def densityInExp(f:ℝ→ℂ)(y:ℝ):ℂ:=f (Real.log y/(2*π))
def cauchy(g:ℝ)(f:ℝ→ℂ)(z:ℂ):ℂ:=
  ∫y in cutSegment g,densityInExp f y/(z-(y:ℂ))
def rawOmega(g:ℝ)(f:ℝ→ℂ)(u:ℂ):ℂ:=
  I/2*(∫v in rapiditySegment g,omegaKernel u v*f v)
def sourceMoment(g:ℝ)(f:ℝ→ℂ):ℂ:=I/2*(∫v in rapiditySegment g,f v)

theorem omega_periodic(g:ℝ)(f:ℝ→ℂ)(u:ℂ):rawOmega g f (u+I)=rawOmega g f u:=by
  unfold rawOmega
  simp only [omega_kernel_period]

theorem expDensity_continuous(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g)):
    ContinuousOn (densityInExp f) (cutSegment g):=by
  have H:∀y∈cutSegment g,0<y:=fun y Y=>lt_of_lt_of_le (Real.exp_pos _) Y.1
  have M:MapsTo (fun y=>Real.log y/(2*π)) (cutSegment g) (rapiditySegment g):=by
    intro y Y
    rw [←expReal_image g G] at Y
    obtain ⟨v,V,E⟩:=Y
    rw [←E]
    change Real.log (expReal v)/(2*π) ∈ rapiditySegment g
    rw [logExpReal]
    exact V
  have L:ContinuousOn (fun y=>Real.log y/(2*π)) (cutSegment g):=by
    apply ContinuousOn.div_const
    intro y Y
    exact (Real.continuousAt_log (H y Y).ne').continuousWithinAt
  exact F.comp L M

theorem cauchy_integrable(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))(z:ℂ)
    (Z:OffCut g z):IntegrableOn (fun y:ℝ=>densityInExp f y/(z-(y:ℂ))) (cutSegment g):=by
  apply ContinuousOn.integrableOn_Icc
  exact (expDensity_continuous g G f F).div (by fun_prop) (fun y Y=>sub_ne_zero.mpr (Z y Y))

theorem actual_cauchy_change(g:ℝ)(G:0<g)(f:ℝ→ℂ)(z:ℂ):
    cauchy g f z=∫v in rapiditySegment g,(2*(π:ℂ))*(expReal v:ℂ)*f v/(z-(expReal v:ℂ)):=by
  let F:=fun y:ℝ=>densityInExp f y/(z-(y:ℂ))
  have H:=integral_image_eq_integral_abs_deriv_smul
    (s:=rapiditySegment g) (f:=expReal) (f':=fun v=>2*π*expReal v) measurableSet_Icc
    (fun v _=>(expReal_jet v).hasDerivWithinAt) expReal_strictMono.injective.injOn F
  rw [expReal_image g G] at H
  unfold cauchy
  rw [H]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  unfold F densityInExp
  dsimp only
  rw [logExpReal,abs_of_pos (by unfold expReal; positivity:0<2*π*expReal v),Complex.real_smul]
  push_cast
  ring

def expPole(g:ℝ)(f:ℝ→ℂ)(z:ℂ)(v:ℝ):ℂ:=
  (expReal v:ℂ)*f v/(z-(expReal v:ℂ))

theorem expPole_cont(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))(z:ℂ)
    (Z:OffCut g z):ContinuousOn (expPole g f z) (rapiditySegment g):=by
  have M:MapsTo expReal (rapiditySegment g) (cutSegment g):=by
    intro v V
    rw [←expReal_image g G]
    exact ⟨v,V,rfl⟩
  have C:Continuous (fun v:ℝ=>(expReal v:ℂ)):=by unfold expReal;fun_prop
  unfold expPole
  exact (C.continuousOn.mul F).div (continuous_const.sub C).continuousOn
    (fun v V=>sub_ne_zero.mpr (Z (expReal v) (M V)))

theorem cauchy_factor(g:ℝ)(G:0<g)(f:ℝ→ℂ)(z:ℂ):
    cauchy g f z=(2*(π:ℂ))*(∫v in rapiditySegment g,expPole g f z v):=by
  rw [←integral_const_mul,actual_cauchy_change g G f z]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  unfold expPole
  ring

theorem actual_omega_cauchy(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))(u:ℂ)
    (Z:OffCut g (expCoord u)):
    rawOmega g f u=sourceMoment g f+I/(2*π)*cauchy g f (expCoord u):=by
  have M:MapsTo expReal (rapiditySegment g) (cutSegment g):=by
    intro v V
    rw [←expReal_image g G]
    exact ⟨v,V,rfl⟩
  have E:(∫v in rapiditySegment g,omegaKernel u v*f v)=
    ∫v in rapiditySegment g,f v+2*expPole g f (expCoord u) v:=by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v V
    dsimp only
    rw [omega_kernel_exp u v (Z _ (M V))]
    unfold expPole
    ring
  have P:IntegrableOn (expPole g f (expCoord u)) (rapiditySegment g):=
    (expPole_cont g G f F (expCoord u) Z).integrableOn_Icc
  have Q:IntegrableOn f (rapiditySegment g):=F.integrableOn_Icc
  unfold rawOmega sourceMoment
  rw [E,integral_add Q (P.const_mul 2),integral_const_mul,cauchy_factor g G f]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

#print axioms actual_cauchy_change
#print axioms actual_omega_cauchy
end AdS5CFT4.Perturbative.QSC.Omega

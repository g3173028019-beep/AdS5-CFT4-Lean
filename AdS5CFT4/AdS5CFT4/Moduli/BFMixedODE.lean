import AdS5CFT4.Moduli.BFMixedKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! True K₀ differential equation by integration of the actual total
hyperbolic derivative. The BF-saturating scalar ψ=z²K₀(pz) then solves
the literal radial Klein-Gordon divergence equation in AdS₅. A real
Lorentzian time dependence e^(pt) supplies negative boundary m²=−p²;
only the radial mode is treated here, not the boundary condition. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real MeasureTheory Set Filter
open scoped Topology

def primitive(p t:ℝ):ℝ:=sinh t*exp (-p*cosh t)
theorem primitive_jet(p t:ℝ):HasDerivAt (primitive p) (moment 1 p t-p*(moment 2 p t-moment 0 p t)) t:=by
  unfold primitive moment
  apply ((hasDerivAt_sinh t).mul (((hasDerivAt_cosh t).const_mul (-p)).exp)).congr_deriv
  simp only [pow_one,pow_zero,one_mul]
  have h:=cosh_sq_sub_sinh_sq t
  linear_combination p*exp (-p*cosh t)*h

theorem primitive_decay {p:ℝ}(pp:0<p):Tendsto (primitive p) atTop (𝓝 0):=by
  have h:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (p/2) (half_pos pp)).comp tendsto_exp_atTop
  have e:Tendsto (fun t:ℝ=>exp t*exp (-(p/2)*exp t)) atTop (𝓝 0):=by simpa [Function.comp_def,rpow_one] using h
  apply squeeze_zero' (f:=primitive p) (g:=fun t=>exp t*exp (-(p/2)*exp t))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold primitive
    exact mul_nonneg (sinh_nonneg_iff.mpr ht) (exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have b:=cosh_bounds ht
    have s:sinh t≤exp t:=by rw [sinh_eq];linarith [exp_nonneg (-t)]
    have d:exp (-p*cosh t)≤exp (-(p/2)*exp t):=by
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left b.1 pp.le]
    unfold primitive
    exact mul_le_mul s d (exp_nonneg _) (exp_nonneg _)
  · exact e

theorem actual_Bessel_relation {p:ℝ}(pp:0<p):Kmoment 1 p=p*(Kmoment 2 p-K0 p):=by
  have inte:IntegrableOn (fun t=>moment 1 p t-p*(moment 2 p t-moment 0 p t)) (Ioi (0:ℝ)):=
    (moment_integrable 1 pp).sub (((moment_integrable 2 pp).sub (moment_integrable 0 pp)).const_mul p)
  have h:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun t _=>primitive_jet p t) inte (primitive_decay pp)
  have e:(∫t in Ioi (0:ℝ),moment 1 p t-p*(moment 2 p t-moment 0 p t))=
      (∫t in Ioi (0:ℝ),moment 1 p t)-∫t in Ioi (0:ℝ),p*(moment 2 p t-moment 0 p t):=
    integral_sub (moment_integrable 1 pp) (((moment_integrable 2 pp).sub (moment_integrable 0 pp)).const_mul p)
  rw [e,integral_const_mul] at h
  have e2:(∫t in Ioi (0:ℝ),moment 2 p t-moment 0 p t)=
      (∫t in Ioi (0:ℝ),moment 2 p t)-∫t in Ioi (0:ℝ),moment 0 p t:=integral_sub (moment_integrable 2 pp) (moment_integrable 0 pp)
  rw [e2] at h
  change Kmoment 1 p-p*(Kmoment 2 p-K0 p)=0-primitive p 0 at h
  simp [primitive] at h
  linarith

theorem K0_first {p:ℝ}(pp:0<p):HasDerivAt K0 (-Kmoment 1 p) p:=measured_moment_derivative 0 pp

theorem K0_second {p:ℝ}(pp:0<p):HasDerivAt (deriv K0) (Kmoment 2 p) p:=by
  have ev:deriv K0=ᶠ[𝓝 p] (fun t=> -Kmoment 1 t):=by
    filter_upwards [eventually_gt_nhds pp] with t ht
    exact (K0_first ht).deriv
  simpa using ((measured_moment_derivative 1 pp).neg.congr_of_eventuallyEq ev)

theorem actual_K0_ODE {p:ℝ}(pp:0<p):p^2*deriv (deriv K0) p+p*deriv K0 p-p^2*K0 p=0:=by
  rw [(K0_first pp).deriv,(K0_second pp).deriv,actual_Bessel_relation pp]
  ring

def BFmode(p z:ℝ):ℝ:=z^2*K0 (p*z)

theorem radial_mode_first {p z:ℝ}(pp:0<p)(zp:0<z):
    HasDerivAt (BFmode p) (2*z*K0 (p*z)-p*z^2*Kmoment 1 (p*z)) z:=by
  unfold BFmode
  apply ((hasDerivAt_pow 2 z).mul ((K0_first (mul_pos pp zp)).comp z ((hasDerivAt_id z).const_mul p))).congr_deriv
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Function.comp_apply]
  ring

theorem radial_mode_second {p z:ℝ}(pp:0<p)(zp:0<z):
    HasDerivAt (deriv (BFmode p)) (2*K0 (p*z)-4*p*z*Kmoment 1 (p*z)+p^2*z^2*Kmoment 2 (p*z)) z:=by
  have ev:deriv (BFmode p)=ᶠ[𝓝 z](fun z=>2*z*K0 (p*z)-p*z^2*Kmoment 1 (p*z)):=by
    filter_upwards [eventually_gt_nhds zp] with t ht
    exact (radial_mode_first pp ht).deriv
  have a:=((hasDerivAt_id z).const_mul 2).mul ((K0_first (mul_pos pp zp)).comp z ((hasDerivAt_id z).const_mul p))
  have b:=((hasDerivAt_pow 2 z).const_mul p).mul ((measured_moment_derivative 1 (mul_pos pp zp)).comp z ((hasDerivAt_id z).const_mul p))
  apply ((a.sub b).congr_of_eventuallyEq ev).congr_deriv
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Function.comp_apply]
  ring

theorem true_BF_radial_ODE {p z:ℝ}(pp:0<p)(zp:0<z):
    z^2*deriv (deriv (BFmode p)) z-3*z*deriv (BFmode p) z+4*BFmode p z-p^2*z^2*BFmode p z=0:=by
  rw [(radial_mode_first pp zp).deriv,(radial_mode_second pp zp).deriv,BFmode,actual_Bessel_relation (mul_pos pp zp)]
  ring
#print axioms actual_K0_ODE
#print axioms true_BF_radial_ODE
end AdS5CFT4.Moduli.BFMixed

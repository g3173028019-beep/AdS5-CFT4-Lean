import AdS5CFT4.Moduli.SpatialCircleKKEquation
import AdS5CFT4.Gauge.AxionScreenEigenReadout
/-! Additional true positive compact momentum contribution to the
neutral soliton scalar Rayleigh form. Use the existing verified
zero-mode lower bound, with no need for a new test-spectrum guess.
A mode at the smooth cap has no boundary energy flux; this is
an explicit domain condition below, rather than assuming that
the derivative stays bounded in the singular u coordinate. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.KK
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Gauge.AxionScreen (p w domain Regular energy normDensity cutoff_limit
  universal_form_lower small_cutoff left_of_one energy_cont norm_cont eqFlux)

def kkDensity(n:ℤ)(φ:ℝ→ℝ)(u:ℝ):ℝ:=(2*(n:ℝ))^2*normDensity φ u/f u
def fullRayleigh(n:ℤ)(φ d:ℝ→ℝ):ℝ:=
   ((∫u in domain,energy φ d u)+(∫u in domain,kkDensity n φ u))/(∫u in domain,normDensity φ u)

theorem kk_local_lower(n:ℤ)(φ:ℝ→ℝ){u:ℝ}(hu:u∈domain):
    (2*(n:ℝ))^2*normDensity φ u≤kkDensity n φ u:=by
  have F:0<f u:=f_pos hu
  have E:f u≤1:=by unfold f;linarith [pow_nonneg hu.1.le 4]
  have N:0≤(2*(n:ℝ))^2*normDensity φ u:=by
    unfold normDensity w
    positivity [hu.1]
  unfold kkDensity
  apply (le_div_iff₀ F).mpr
  simpa using mul_le_mul_of_nonneg_left E N

theorem circle_form_lower {φ d:ℝ→ℝ}(R:Regular φ d)(n:ℤ)
    (finite_kk:IntegrableOn (kkDensity n φ) domain):
    23/2+4*(n:ℝ)^2≤fullRayleigh n φ d:=by
  have H: (2*(n:ℝ))^2*(∫u in domain,normDensity φ u)≤∫u in domain,kkDensity n φ u:=by
    rw [←integral_const_mul]
    exact integral_mono_ae (R.finite_norm.const_mul _) finite_kk
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu=>kk_local_lower n φ hu))
  have E:=universal_form_lower R
  unfold fullRayleigh
  apply (le_div_iff₀ R.positive_norm).mpr
  nlinarith

structure CircleEigenMode (φ d:ℝ→ℝ)(n:ℤ)(μ:ℝ) extends Regular φ d:Prop where
  finite_kk:IntegrableOn (kkDensity n φ) domain
  equation:∀u∈domain,HasDerivAt (fun x=>p x*d x)
    (((2*(n:ℝ))^2*w u/f u-μ^2*w u)*φ u) u
  uv_flux:Tendsto (eqFlux φ d) (𝓝[>] (0:ℝ)) (𝓝 0)
  cap_flux:Tendsto (eqFlux φ d) (𝓝[<] (1:ℝ)) (𝓝 0)

theorem actual_mode_solves {φ d:ℝ→ℝ}{n:ℤ}{μ:ℝ}(R:CircleEigenMode φ d n μ)
    {L:ℝ}(lp:0<L)(x:Point)(hu:x 4∈domain):
    divergence L μ (2*(n:ℝ)) φ d x=0:=by
  rw [actual_divergence lp μ (2*(n:ℝ)) φ d x hu (R.equation _ hu)]
  ring

theorem actual_circle_flux_jet {φ d:ℝ→ℝ}{n:ℤ}{μ:ℝ}(R:CircleEigenMode φ d n μ)
    (u:ℝ)(hu:u∈domain):
    HasDerivAt (eqFlux φ d) (energy φ d u+kkDensity n φ u-μ^2*normDensity φ u) u:=by
  convert (R.equation u hu).mul (R.actual_deriv u hu) using 1
  · rfl
  · unfold energy kkDensity normDensity;ring

theorem actual_circle_rayleigh {φ d:ℝ→ℝ}{n:ℤ}{μ:ℝ}(R:CircleEigenMode φ d n μ):
    μ^2=fullRayleigh n φ d:=by
  have E:=cutoff_limit R.finite_energy
  have J:=cutoff_limit R.finite_kk
  have N:=cutoff_limit R.finite_norm
  have A:=R.uv_flux
  have B:=R.cap_flux.comp left_of_one
  have O:=(E.add J).sub (N.const_mul (μ^2))
  have F:=B.sub A
  have H:Tendsto (fun t=>(∫u in t..1-t,energy φ d u)+(∫u in t..1-t,kkDensity n φ u)-
      μ^2*(∫u in t..1-t,normDensity φ u)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply (show Tendsto (fun t=>eqFlux φ d (1-t)-eqFlux φ d t) (𝓝[>] (0:ℝ)) (𝓝 0)
      by simpa [Function.comp_def] using F).congr'
    filter_upwards [small_cutoff] with t ht
    have ab:t≤1-t:=by linarith [ht.2]
    have S:Icc t (1-t)⊆domain:=fun u hu=>⟨ht.1.trans_le hu.1,hu.2.trans_lt (by linarith [ht.1])⟩
    have eI:=((energy_cont R.toRegular).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
    have nI:=((norm_cont R.toRegular).mono S).intervalIntegrable_of_Icc ab (μ:=volume)
    have jI:IntervalIntegrable (kkDensity n φ) volume t (1-t):=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).2 (R.finite_kk.mono_set (Ioc_subset_Icc_self.trans S))
    have D:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=t) (b:=1-t)
      (fun u hu=>actual_circle_flux_jet R u (S (by simpa [uIcc_of_le ab] using hu)))
      ((eI.add jI).sub (nI.const_mul (μ^2)))
    rw [intervalIntegral.integral_sub (eI.add jI) (nI.const_mul (μ^2)),intervalIntegral.integral_add eI jI,
      intervalIntegral.integral_const_mul] at D
    exact D.symm
  have K:=tendsto_nhds_unique O H
  unfold fullRayleigh
  apply (eq_div_iff R.positive_norm.ne').mpr
  linarith

theorem spectral_KK_lower {φ d:ℝ→ℝ}{n:ℤ}{μ:ℝ}(R:CircleEigenMode φ d n μ):
    23/2+4*(n:ℝ)^2≤μ^2:=by
  rw [actual_circle_rayleigh R]
  exact circle_form_lower R.toRegular n R.finite_kk

/-- Because the circle really collapses, continuity of the same
mode at the tip means every angular ray has the same limit. A
nonzero integer mode then necessarily has zero tip amplitude. -/
theorem nonzero_circle_tip_zero {φ:ℝ→ℝ}{n:ℤ}(hn:n≠0){c a:ℝ}
    (radial:Tendsto φ (𝓝[<] (1:ℝ)) (𝓝 c))
    (sameTip:∀χ:ℝ,Tendsto (fun u=>φ u*cos (2*(n:ℝ)*χ)) (𝓝[<] (1:ℝ)) (𝓝 a)):
    c=0:=by
  have A:Tendsto φ (𝓝[<] (1:ℝ)) (𝓝 a):=by simpa using sameTip 0
  have E:=tendsto_nhds_unique radial A
  have nn:(n:ℝ)≠0:=by exact_mod_cast hn
  have C:=sameTip (π/(2*(n:ℝ)))
  rw [show 2*(n:ℝ)*(π/(2*(n:ℝ)))=π by field_simp [nn],cos_pi] at C
  have B:Tendsto (fun u=> -φ u) (𝓝[<] (1:ℝ)) (𝓝 a):=by simpa only [mul_neg_one] using C
  have F:=tendsto_nhds_unique radial.neg B
  linarith

#print axioms circle_form_lower
#print axioms actual_mode_solves
#print axioms actual_circle_rayleigh
#print axioms spectral_KK_lower
#print axioms nonzero_circle_tip_zero
end AdS5CFT4.Moduli.SpatialCircle.KK

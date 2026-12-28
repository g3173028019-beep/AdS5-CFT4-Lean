import AdS5CFT4.Localization.NearBPSCuspAreaWeight
import AdS5CFT4.Localization.NearBPSCuspCoupling
/-! Exact finite-profile area and compact integration-by-parts.
We retain the actual cutoff rather than replacing σ by one near the
poles. The interval scalar deformation term -tanh τ σ' has exactly
the same mass as the area variation for every compact profile n.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Interval
namespace AdS5CFT4.Localization.NearBPSCusp
def outer(n:ℕ):ℝ:=(n:ℝ)+2
def profileWard(n:ℕ):ℝ:=
  ∫t in (-outer n)..outer n,-k t*deriv (sigma n) t
lemma profile_endpoints(n:ℕ):sigma n (outer n)=0 ∧ sigma n (-outer n)=0:=by
  constructor <;> apply sigma_zero
  · unfold outer;rw [abs_of_nonneg (by positivity)]
  · unfold outer;rw [abs_neg,abs_of_nonneg (by positivity)]
lemma area_supported(n:ℕ):
    Function.support (fun t:ℝ↦areaWeight t*sigma n t) ⊆ Ioc (-outer n) (outer n):=by
  intro t T
  have H:|t|<outer n:=by
    by_contra! H
    have E:=sigma_zero n H
    exact T (by simp [E])
  have G:=abs_lt.mp H
  exact ⟨G.1,G.2.le⟩
lemma area_finite(n:ℕ):
    (∫t in (-outer n)..outer n,areaWeight t*sigma n t)=profileArea n:=
  intervalIntegral.integral_eq_integral_of_support_subset (area_supported n)
theorem exact_Ward_profile(n:ℕ):profileWard n=profileArea n:=by
  have H(t:ℝ):HasDerivAt (fun t↦k t*sigma n t)
      (areaWeight t*sigma n t+k t*deriv (sigma n) t) t:=by
    have D:HasDerivAt (sigma n) (deriv (sigma n) t) t:=
      ((sigma_smooth n).differentiable (by norm_num) t).hasDerivAt
    simpa [areaWeight,add_comm,mul_comm] using (k_jet t).fun_mul D
  have C:Continuous (fun t↦k t*deriv (sigma n) t):=by
    apply Continuous.mul
    · exact (show Differentiable ℝ k from fun t↦(k_jet t).differentiableAt).continuous
    · exact (sigma_smooth n).continuous_deriv (by norm_num)
  have D:Continuous (fun t↦areaWeight t*sigma n t):=by
    exact ((show Differentiable ℝ h from fun t↦(h_jet t).differentiableAt).continuous.pow 2).mul (sigma_smooth n).continuous
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -outer n) (b:=outer n) (fun x _↦H x)
    ((D.intervalIntegrable _ _).add (C.intervalIntegrable _ _))
  rw [intervalIntegral.integral_add (D.intervalIntegrable _ _) (C.intervalIntegrable _ _),
      area_finite,(profile_endpoints n).1,(profile_endpoints n).2,mul_zero,mul_zero,sub_self] at E
  unfold profileWard
  simp only [neg_mul,intervalIntegral.integral_neg]
  linarith
theorem strict_Ward_limit:Tendsto profileWard atTop (𝓝 2):=by
  rw [show profileWard=profileArea from funext exact_Ward_profile]
  exact profile_limit
def movedArea(n:ℕ)(φ ε:ℝ):ℝ:=
  ∫t:ℝ,∫ψ in (0:ℝ)..(π-φ-ε*sigma n t),areaDensity t ψ
/-- Actual area integral of the spherical wedge, with the compact
longitude perturbation. The inner interval is oriented; it is a
positive width for small epsilon at every interior φ. -/
theorem actual_moved_area(n:ℕ)(φ ε:ℝ):
    movedArea n φ ε=2*(π-φ)-ε*profileArea n:=by
  unfold movedArea
  simp_rw [actual_area,intervalIntegral.integral_const,sub_zero,smul_eq_mul,show ∀t:ℝ,(π-φ-ε*sigma n t)*h t^2=
    (π-φ)*areaWeight t-ε*(areaWeight t*sigma n t) by intro;unfold areaWeight;ring]
  rw [integral_sub (weight_int.const_mul _) ((profile_int n).const_mul _),integral_const_mul,integral_const_mul,
    actual_weight_mass]
  unfold profileArea
  ring
theorem moved_area_jet(n:ℕ)(φ:ℝ):
    HasDerivAt (movedArea n φ) (-profileArea n) 0:=by
  have H:=((hasDerivAt_id (0:ℝ)).mul_const (profileArea n)).const_sub (2*(π-φ))
  convert H using 1
  · funext ε;exact actual_moved_area n φ ε
  · simp
#print axioms exact_Ward_profile
#print axioms actual_moved_area
end AdS5CFT4.Localization.NearBPSCusp

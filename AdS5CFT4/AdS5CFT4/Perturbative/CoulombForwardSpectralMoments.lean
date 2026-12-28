import AdS5CFT4.Perturbative.CoulombForwardBoxThreshold
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Genuine full positive-threshold spectral moments of the measured
massive W forward scalar box. No assumption of a dispersion relation:
integrability and the exact compact polynomial moment follow from
the actual velocity primitive and the nonnegative-derivative FTC. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open Real Filter Set MeasureTheory
open scoped Topology Interval

def velocityDensity(n:ℕ)(y:ℝ):ℝ:=y^2*(1-y^2)^n
def velocityPrimitive(n:ℕ)(b:ℝ):ℝ:=∫y in 0..b,velocityDensity n y
def spectralDensity(M:ℝ)(n:ℕ)(s:ℝ):ℝ:=beta M s/(M*s^(n+2))
def spectralScale(M:ℝ)(n:ℕ):ℝ:=2/(M*(4*M)^(n+1))
def spectralPrimitive(M:ℝ)(n:ℕ)(s:ℝ):ℝ:=spectralScale M n*velocityPrimitive n (beta M s)

theorem velocity_cont(n:ℕ):Continuous (velocityDensity n):=by unfold velocityDensity;fun_prop
theorem velocity_jet(n:ℕ)(b:ℝ):HasDerivAt (velocityPrimitive n) (velocityDensity n b) b:=
  ((velocity_cont n).integral_hasStrictDerivAt 0 b).hasDerivAt
theorem velocityPrimitive_cont(n:ℕ):Continuous (velocityPrimitive n):=continuous_iff_continuousAt.mpr
  (fun b=>(velocity_jet n b).continuousAt)

theorem beta_jet {M s:ℝ}(P:0<M)(S:4*M<s):HasDerivAt (beta M) (2*M/(s^2*beta M s)) s:=by
  have S0:0<s:=by linarith
  have C:HasDerivAt (fun x:ℝ=>1-4*M/x) (4*M/s^2) s:=by
    convert (hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_const s (4*M)).div (hasDerivAt_id s) S0.ne') using 1
    · rfl
    · simp only [id_eq];ring
  have E:0<1-4*M/s:=sub_pos.mpr ((div_lt_one S0).mpr S)
  have T:= (Real.hasDerivAt_sqrt E.ne').comp s C
  convert T using 1
  · rfl
  · unfold beta
    ring

theorem spectralPrimitive_jet {M:ℝ}(P:0<M)(n:ℕ)(s:ℝ)(S:4*M<s):
    HasDerivAt (spectralPrimitive M n) (spectralDensity M n s) s:=by
  have S0:0<s:=by linarith
  obtain ⟨B,_,E⟩:=beta_data P S
  have T:=((velocity_jet n (beta M s)).comp s (beta_jet P S)).const_mul (spectralScale M n)
  convert T using 1
  · rfl
  · unfold spectralDensity spectralScale velocityDensity
    rw [E,show 1-(1-4*M/s)=4*M/s by ring,div_pow,pow_succ (4*M) n,pow_add s n 2]
    have K:4*M≠0:=by positivity
    have N:(4*M)^n≠0:=pow_ne_zero _ K
    have Q:beta M s^2*s=s-4*M:=by rw [E];field_simp [S0.ne']
    field_simp [P.ne',S0.ne',B.ne',K,N]
    linear_combination 4*Q

theorem beta_limit(M:ℝ):Tendsto (beta M) atTop (𝓝 1):=by
  have T:Tendsto (fun s:ℝ=>1-4*M/s) atTop (𝓝 (1:ℝ)):=by
    simpa only [mul_zero,sub_zero,div_eq_mul_inv] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (4*M))
  have C:=Real.continuous_sqrt.continuousAt.tendsto.comp T
  change Tendsto (beta M) atTop (𝓝 (sqrt 1)) at C
  rw [sqrt_one] at C
  exact C

theorem spectralPrimitive_cont_at {M:ℝ}(P:0<M)(n:ℕ):ContinuousAt (spectralPrimitive M n) (4*M):=by
  have C:ContinuousAt (fun s:ℝ=>1-4*M/s) (4*M):=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id (by positivity))
  exact ((velocityPrimitive_cont n).continuousAt.comp
    (Real.continuous_sqrt.continuousAt.comp C)).const_mul _

theorem spectralPrimitive_boundary {M:ℝ}(P:0<M)(n:ℕ):spectralPrimitive M n (4*M)=0:=by
  have E:beta M (4*M)=0:=by unfold beta;rw [div_self (by positivity),sub_self,sqrt_zero]
  simp [spectralPrimitive,E,velocityPrimitive]

theorem spectralPrimitive_limit(M:ℝ)(n:ℕ):
    Tendsto (spectralPrimitive M n) atTop (𝓝 (spectralScale M n*velocityPrimitive n 1)):=
  (((velocityPrimitive_cont n).continuousAt.tendsto.comp (beta_limit M))).const_mul _

theorem spectral_density_nonneg {M:ℝ}(P:0<M)(n:ℕ)(s:ℝ)(S:4*M<s):0 ≤ spectralDensity M n s:=by
  unfold spectralDensity beta
  have A:0<s:=by linarith
  positivity

theorem spectral_moment_integrable {M:ℝ}(P:0<M)(n:ℕ):
    IntegrableOn (spectralDensity M n) (Ioi (4*M)) :=
  integrableOn_Ioi_deriv_of_nonneg (spectralPrimitive_cont_at P n).continuousWithinAt
    (fun s S=>spectralPrimitive_jet P n s S) (fun s S=>spectral_density_nonneg P n s S)
    (spectralPrimitive_limit M n)

theorem actual_spectral_moment {M:ℝ}(P:0<M)(n:ℕ):
    (∫s in Ioi (4*M),spectralDensity M n s)=spectralScale M n*velocityPrimitive n 1:=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (spectralPrimitive_cont_at P n).continuousWithinAt
    (fun s S=>spectralPrimitive_jet P n s S) (fun s S=>spectral_density_nonneg P n s S)
    (spectralPrimitive_limit M n),spectralPrimitive_boundary P n,sub_zero]

#print axioms spectral_moment_integrable
#print axioms actual_spectral_moment
end AdS5CFT4.Perturbative.CoulombForward

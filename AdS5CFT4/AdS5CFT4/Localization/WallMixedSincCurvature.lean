import Mathlib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
/-! Actual coincidence coefficient of the trigonometric FI root using
global sine remainder bounds and the continuous logarithm divided
slope. This is a controlled genuine limit, not termwise formal
differentiation of a vanishing numerator and denominator. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WallMixed

def sincResponse(x:ℝ):ℝ:= -log (sinc x)
theorem deficit_bounds(x:ℝ):
    x^2/6-x^4/120≤1-sinc x ∧ 1-sinc x≤x^2/6:=by
  wlog H:0≤x generalizing x
  · have J:=this (-x) (by linarith)
    simpa [sinc_neg,show (-x)^4=x^4 by ring] using J
  rcases H.eq_or_lt with H|H
  · subst x
    simp
  · rw [sinc_of_ne_zero H.ne']
    refine ⟨?_,?_⟩
    · have S: (x-x^3/6+x^5/120)/x=1-x^2/6+x^4/120:=by field_simp [H.ne']
      have K:sin x/x≤(x-x^3/6+x^5/120)/x:=div_le_div_of_nonneg_right (sin_le_sub_cube_add_pow_five H.le) H.le
      rw [S] at K
      linarith
    · have K:(x-x^3/6)/x ≤ sin x/x:=div_le_div_of_nonneg_right (sin_ge_sub_cube H.le) H.le
      rw [show (x-x^3/6)/x=1-x^2/6 by field_simp [H.ne']] at K
      linarith

theorem scaled_deficit_limit(a:ℝ):
    Tendsto (fun u:ℝ↦(1-sinc (a*u))/u^2) (𝓝[≠] (0:ℝ)) (𝓝 (a^2/6)):=by
  have T:Tendsto (fun u:ℝ↦a^2/6-a^4*u^2/120) (𝓝[≠] (0:ℝ)) (𝓝 (a^2/6)):=by
    have C:Continuous (fun u:ℝ↦a^2/6-a^4*u^2/120):=by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' T tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u U
    have N:u≠0:=U
    apply (le_div_iff₀ (sq_pos_of_ne_zero N)).mpr
    have K: (a^2/6-a^4*u^2/120)*u^2=(a*u)^2/6-(a*u)^4/120:=by ring
    rw [K]
    exact (deficit_bounds (a*u)).1
  · filter_upwards [self_mem_nhdsWithin] with u U
    have N:u≠0:=U
    apply (div_le_iff₀ (sq_pos_of_ne_zero N)).mpr
    rw [show a^2/6*u^2=(a*u)^2/6 by ring]
    exact (deficit_bounds (a*u)).2

theorem log_slope_cont:ContinuousAt (dslope log 1) 1:=
  continuousAt_dslope_same.mpr (hasDerivAt_log one_ne_zero).differentiableAt
theorem log_slope_one:dslope log 1 1=1:=by rw [dslope_same,(hasDerivAt_log one_ne_zero).deriv,inv_one]

theorem sincResponse_factor(x:ℝ):
    sincResponse x=(1-sinc x)*dslope log 1 (sinc x):=by
  have J:=sub_smul_dslope log 1 (sinc x)
  rw [Real.log_one,sub_zero,smul_eq_mul] at J
  unfold sincResponse
  linear_combination J

theorem sincResponse_limit(a:ℝ):
    Tendsto (fun u:ℝ↦sincResponse (a*u)/u^2) (𝓝[≠] (0:ℝ)) (𝓝 (a^2/6)):=by
  have C:Continuous (fun u:ℝ↦sinc (a*u)):=continuous_sinc.comp (continuous_const.mul continuous_id)
  have S:Tendsto (fun u:ℝ↦sinc (a*u)) (𝓝[≠] (0:ℝ)) (𝓝 1):=by
    simpa [sinc_zero] using (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have D:=log_slope_cont.tendsto.comp S
  rw [log_slope_one] at D
  have R: (fun u:ℝ↦sincResponse (a*u)/u^2)=
      (fun u:ℝ↦((1-sinc (a*u))/u^2)*dslope log 1 (sinc (a*u))):=by
    funext u
    rw [sincResponse_factor]
    ring
  rw [R]
  simpa using (scaled_deficit_limit a).mul D
#print axioms sincResponse_limit
end AdS5CFT4.Localization.WallMixed

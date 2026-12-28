import AdS5CFT4.SUSY.CrossedDOPhysicalDDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! The true crossed-wave dDisc phase at a double-trace tower has no
linear term in the anomalous dimension. This is an actual punctured
real limit of the exact sine factor, not a Taylor coefficient ansatz. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Filter Set
open scoped Topology

def doubleTraceDim(δ:ℝ)(l n:ℕ)(γ:ℝ):ℝ:=2*δ+(l:ℝ)+2*(n:ℝ)+γ

lemma actual_double_trace_low(δ γ:ℝ)(l n:ℕ):
    physLow (doubleTraceDim δ l n γ) l=δ+n-1+γ/2:=by
  unfold physLow doubleTraceDim
  ring

theorem actual_double_trace_twist_weight(δ γ:ℝ)(l n:ℕ):
    twistPhaseWeight δ (doubleTraceDim δ l n γ) l=2*(Real.sin (π*γ/2))^2:=by
  unfold twistPhaseWeight doubleTraceDim
  rw [show π*((2*δ+(l:ℝ)+2*(n:ℝ)+γ-(l:ℝ))/2-δ)=π*γ/2+(n:ℝ)*π by ring,
    Real.sin_add_nat_mul_pi,mul_pow,←pow_mul,show n*2=2*n by omega,pow_mul]
  norm_num

lemma actual_gamma_scale_punctured:Tendsto (fun γ:ℝ=>π*γ/2) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)):=by
  apply tendsto_inf.mpr
  constructor
  · have C:ContinuousAt (fun γ:ℝ=>π*γ/2) 0:=by fun_prop
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0)
  · apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have N:γ≠0:=hγ
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero N) (by norm_num)

theorem actual_gamma_sine_quadratic:
    Tendsto (fun γ:ℝ=>2*(Real.sin (π*γ/2))^2/γ^2) (𝓝[≠] (0:ℝ)) (𝓝 (π^2/2)):=by
  have A:=Real.tendsto_sin_div_nhdsNE_zero.comp actual_gamma_scale_punctured
  have B:=(A.pow 2).const_mul (π^2/2)
  simp only [one_pow,mul_one] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have N:γ≠0:=hγ
  change (π^2/2)*(Real.sin (π*γ/2)/(π*γ/2))^2=_
  field_simp [Real.pi_ne_zero,N]

theorem actual_double_trace_phase_quadratic(δ:ℝ)(l n:ℕ):
    Tendsto (fun γ:ℝ=>twistPhaseWeight δ (doubleTraceDim δ l n γ) l/γ^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (π^2/2)):=by
  simp_rw [actual_double_trace_twist_weight]
  exact actual_gamma_sine_quadratic

#print axioms actual_double_trace_twist_weight
#print axioms actual_double_trace_phase_quadratic
end AdS5CFT4.SUSY.CrossedDO

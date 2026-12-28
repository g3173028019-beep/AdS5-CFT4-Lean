import Mathlib
/-! Genuine regularized hyperbolic root factor for the finite-color
Neumann hemisphere with many massless boundary fundamental hypers.
No division by the Vandermonde at its collisions. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
def sinhc(z:ℝ):ℝ:=if z=0 then 1 else sinh z/z
theorem sinhc_zero:sinhc 0=1:=by simp [sinhc]
theorem sinhc_mul(z:ℝ):z*sinhc z=sinh z:=by
  by_cases Z:z=0
  · simp [Z]
  · simp [sinhc,Z,mul_div_cancel₀]
theorem sinhc_even(z:ℝ):sinhc (-z)=sinhc z:=by
  by_cases Z:z=0 <;> simp [sinhc,Z,sinh_neg]
theorem sinhc_abs(z:ℝ):sinhc |z|=sinhc z:=by
  rcases le_total 0 z with Z|Z
  · rw [abs_of_nonneg Z]
  · rw [abs_of_nonpos Z,sinhc_even]
theorem sinhc_ge(z:ℝ):1 ≤ sinhc z:=by
  rw [←sinhc_abs]
  by_cases Z:z=0
  · simp [Z,sinhc]
  · have A:=abs_pos.mpr Z
    rw [sinhc,if_neg A.ne',le_div_iff₀ A,one_mul]
    exact self_le_sinh_iff.mpr A.le
theorem sinhc_pos(z:ℝ):0<sinhc z:=zero_lt_one.trans_le (sinhc_ge z)
theorem sinhc_bound(z:ℝ):sinhc z≤exp |z|:=by
  rw [←sinhc_abs]
  by_cases Z:z=0
  · simp [Z,sinhc]
  · have A:=abs_pos.mpr Z
    obtain ⟨c,C,E⟩:=exists_deriv_eq_slope sinh A continuous_sinh.continuousOn (differentiable_sinh.differentiableOn)
    have H:cosh c=sinhc |z|:=by simpa [Real.deriv_sinh,sinh_zero,sub_zero,sinhc,A.ne'] using E
    rw [←H]
    have Q:cosh c≤cosh |z|:=cosh_le_cosh.mpr (by rw [abs_of_pos C.1,abs_abs];exact C.2.le)
    refine Q.trans ?_
    rw [cosh_eq]
    have J:exp (-|z|)≤exp |z|:=exp_le_exp.mpr (by linarith [abs_nonneg z])
    linarith
theorem sinhc_meas:Measurable sinhc:=by
  unfold sinhc
  exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const (continuous_sinh.measurable.div measurable_id)
theorem sinhc_at_zero:Tendsto sinhc (𝓝 0) (𝓝 1):=by
  have H:Tendsto (fun z:ℝ↦exp |z|) (𝓝 0) (𝓝 1):=by
    have C:Continuous (fun z:ℝ↦exp |z|):=by fun_prop
    simpa using C.continuousAt.tendsto (x:=0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H sinhc_ge sinhc_bound
#print axioms sinhc_bound
#print axioms sinhc_at_zero
end AdS5CFT4.Localization.BoundaryFlavor

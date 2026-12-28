import Mathlib
/-! Actual compact-support Hardy square identity in the AdS₂
near-horizon coordinate ρ for a static transverse vector root.
This proves positivity for the selected exact frozen throat energy,
not stability of the whole RN exterior or of time-dependent modes. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffCartan
open Real Set MeasureTheory intervalIntegral
open scoped Interval Topology
theorem hardy_flux_jet {f:ℝ→ℝ}(hf:ContDiff ℝ 1 f)(r:ℝ):
    HasDerivAt (fun x=>x*f x^2/2)
      (f r^2/2+r*f r*deriv f r) r:=by
  have F:=((hf.differentiable (by norm_num)) r).hasDerivAt
  apply (((hasDerivAt_id r).mul (F.pow 2)).div_const 2).congr_deriv
  simp only [Pi.pow_apply,id_eq]
  ring

theorem hardy_flux_integral {f:ℝ→ℝ}(hf:ContDiff ℝ 1 f)(a b:ℝ)
    (ha:f a=0)(hb:f b=0):
    (∫ r in a..b,(f r^2/2+r*f r*deriv f r))=0:=by
  let M:ℝ→ℝ:=fun r=>r*f r^2/2
  have E:deriv M=fun r=>f r^2/2+r*f r*deriv f r:=funext (fun r=>(hardy_flux_jet hf r).deriv)
  have C:ContDiff ℝ 1 M:=by
    unfold M
    exact (contDiff_id.mul (hf.pow 2)).div_const 2
  rw [←E,intervalIntegral.integral_deriv_eq_sub (fun r _=>C.differentiable (by norm_num) r)
    ((contDiff_one_iff_deriv.mp C).2.intervalIntegrable ..)]
  simp [M,ha,hb]

theorem actual_hardy_exact {f:ℝ→ℝ}(hf:ContDiff ℝ 1 f)(a b c:ℝ)
    (ha:f a=0)(hb:f b=0):
    (∫ r in a..b,(r^2*(deriv f r)^2-c*f r^2))=
      ∫ r in a..b,((r*deriv f r+f r/2)^2+(1/4-c)*f r^2):=by
  have d:Continuous (deriv f):=(contDiff_one_iff_deriv.mp hf).2
  have f0:Continuous f:=hf.continuous
  have E(r:ℝ): r^2*(deriv f r)^2-c*f r^2=
    ((r*deriv f r+f r/2)^2+(1/4-c)*f r^2)-
      (f r^2/2+r*f r*deriv f r):=by ring
  simp_rw [E]
  rw [intervalIntegral.integral_sub]
  · rw [hardy_flux_integral hf a b ha hb,sub_zero]
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop

theorem actual_frozen_positive {f:ℝ→ℝ}(hf:ContDiff ℝ 1 f){a b:ℝ}
    (hab:a≤b)(ha:f a=0)(hb:f b=0):
    0≤∫ r in a..b,(r^2*(deriv f r)^2-(2/9)*f r^2):=by
  rw [actual_hardy_exact hf a b (2/9) ha hb]
  apply intervalIntegral.integral_nonneg hab
  intro r _
  have C:(0:ℝ)≤1/4-2/9:=by norm_num
  exact add_nonneg (sq_nonneg _) (mul_nonneg C (sq_nonneg _))
#print axioms actual_hardy_exact
#print axioms actual_frozen_positive
end AdS5CFT4.Gauge.RNOffCartan

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed
/-! Genuine Dyson/Picard iterated integrals for an arbitrary
continuous linear coefficient on a finite interval. The
factorial estimate does not require a single small time step.
This will extend the original STU local solutions through any
nonsingular exterior compact band. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactLinear
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev End(E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]:=E→L[ℝ]E
def dysonStep(A:ℝ→End E)(r0:ℝ)(a:E):ℕ→ℝ→E
  | 0 => fun _=>a
  | n+1 => fun r=>∫ t in r0..r,A t (dysonStep A r0 a n t)
theorem dyson_step_continuous{A:ℝ→End E}(H:Continuous A)(r0:ℝ)(a:E):
    ∀n,Continuous (dysonStep A r0 a n):=by
  intro n
  induction n with
  | zero=>exact continuous_const
  | succ n IH=>
    have B:Continuous (fun t=>A t (dysonStep A r0 a n t)):=H.clm_apply IH
    exact (intervalIntegral.differentiable_integral_of_continuous B).continuous
theorem dyson_step_zero(A:ℝ→End E)(r0:ℝ)(a:E)(n:ℕ):dysonStep A r0 a (n+1) r0=0:=by
  simp [dysonStep]
theorem dyson_step_d{A:ℝ→End E}(H:Continuous A)(r0:ℝ)(a:E)(n:ℕ)(r:ℝ):
    HasDerivAt (dysonStep A r0 a (n+1)) (A r (dysonStep A r0 a n r)) r:=by
  have B:Continuous (fun t=>A t (dysonStep A r0 a n t)):=H.clm_apply (dyson_step_continuous H r0 a n)
  exact intervalIntegral.integral_hasDerivAt_right (B.intervalIntegrable _ _)
    B.aestronglyMeasurable.stronglyMeasurableAtFilter B.continuousAt
def dysonMajor(E0 M:ℝ)(r0:ℝ)(n:ℕ)(r:ℝ):ℝ:=E0*M^n*|r-r0|^n/(n.factorial:ℝ)
theorem dyson_major_nonneg{E0 M:ℝ}(ep:0≤E0)(mp:0≤M)(r0:ℝ)(n:ℕ)(r:ℝ):0≤dysonMajor E0 M r0 n r:=by
  unfold dysonMajor; positivity
theorem dyson_major_succ(E0 M:ℝ)(r0:ℝ)(n:ℕ)(r:ℝ):
    (∫ t in Ι r0 r,M*dysonMajor E0 M r0 n t)=dysonMajor E0 M r0 (n+1) r:=by
  have E:(fun t=>M*dysonMajor E0 M r0 n t)=fun t=>(E0*M^(n+1)/(n.factorial:ℝ))*|t-r0|^n:=by
    funext t;unfold dysonMajor;rw [pow_succ];ring
  rw [E,MeasureTheory.integral_const_mul,integral_pow_abs_sub_uIoc]
  unfold dysonMajor
  rw [Nat.factorial_succ]
  push_cast
  have N:(n.factorial:ℝ)≠0:=by positivity
  field_simp [N,(show (n:ℝ)+1≠0 by positivity)] <;>ring
theorem dyson_actual_bound{A:ℝ→End E}(H:Continuous A){l r0 u:ℝ}(H0:r0∈Icc l u)
    (a:E){M:ℝ}(mp:0≤M)(B:∀r∈Icc l u,‖A r‖≤M):
    ∀n r,r∈Icc l u→‖dysonStep A r0 a n r‖≤dysonMajor ‖a‖ M r0 n r:=by
  intro n
  induction n with
  | zero=>intro r _;simp [dysonMajor,dysonStep]
  | succ n IH=>
    intro r R
    have TM:∀t∈Ι r0 r,t∈Icc l u:=by
      intro t T
      have U:=uIoc_subset_uIcc T
      exact ⟨(le_min H0.1 R.1).trans U.1,U.2.trans (max_le H0.2 R.2)⟩
    have B2:∀t∈Ι r0 r,‖A t (dysonStep A r0 a n t)‖≤M*dysonMajor ‖a‖ M r0 n t:=by
      intro t T
      exact ((A t).le_opNorm _).trans (mul_le_mul (B t (TM t T)) (IH t (TM t T)) (norm_nonneg _) mp)
    have C:Continuous (fun t=>M*dysonMajor ‖a‖ M r0 n t):=by unfold dysonMajor;fun_prop
    change ‖∫ t in r0..r,A t (dysonStep A r0 a n t)‖≤_
    rw [norm_integral_eq_norm_integral_uIoc,←dyson_major_succ]
    apply MeasureTheory.norm_integral_le_of_norm_le (C.intervalIntegrable _ _).def'
    filter_upwards [ae_restrict_mem (measurableSet_uIoc)] with t ht
    exact B2 t ht
#print axioms dyson_actual_bound
end AdS5CFT4.Gauge.CompactLinear

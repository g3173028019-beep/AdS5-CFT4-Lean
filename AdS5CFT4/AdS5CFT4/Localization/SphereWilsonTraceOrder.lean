import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! # Actual quadratic path-ordered trace on a closed parameter interval
For the standard fundamental colour normalization
Tr(Tᵃ Tᵇ)=δᵃᵇ/2, the quadratic path-ordered term is a sum over
equal colours of the actual triangular parameter integrals divided
by 2N. A primitive and its derivative prove that each triangular
integral is exactly half its fully integrated square. This explains
the 1/(4N) normalization used in the measured Gaussian colour
calculation, without dropping a time ordering by a counting rule.
The continuous test-source computation is not a construction of
all singular interacting gauge-field configurations.
-/
open Real MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereWilsonTraceOrder
def primitive(f:ℝ→ℝ)(t:ℝ):ℝ:=∫s in (0:ℝ)..t,f s
theorem primitive_D {f:ℝ→ℝ}(F:Continuous f)(t:ℝ):
    HasDerivAt (primitive f) (f t) t:=
  intervalIntegral.integral_hasDerivAt_right (F.intervalIntegrable _ _) F.stronglyMeasurable.stronglyMeasurableAtFilter F.continuousAt
theorem primitive_cont {f:ℝ→ℝ}(F:Continuous f):Continuous (primitive f):=continuous_iff_continuousAt.mpr (fun t ↦(primitive_D F t).continuousAt)
def ordered(f:ℝ→ℝ)(L:ℝ):ℝ:=∫t in (0:ℝ)..L,f t*(∫s in (0:ℝ)..t,f s)
theorem order_exact {f:ℝ→ℝ}(F:Continuous f){L:ℝ}(L0:0≤L):
    ordered f L=(∫t in (0:ℝ)..L,f t)^2/2:=by
  have D(t:ℝ):HasDerivAt (fun t ↦(primitive f t)^2/2) (f t*primitive f t) t:=by
    apply (((primitive_D F t).pow 2).div_const 2).congr_deriv
    norm_num;ring
  have C:Continuous (fun t ↦f t*primitive f t):=F.mul (primitive_cont F)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le L0
    (fun t _ ↦(D t).continuousAt.continuousWithinAt)
    (fun t _ ↦D t) (C.intervalIntegrable _ _)
  simpa [ordered,primitive] using H
def orderedTrace {D:ℕ}(N:ℕ)(f:Fin D→ℝ→ℝ)(L:ℝ):ℝ:=(∑i,ordered (f i) L)/(2*N)
theorem trace_exact {D N:ℕ}(N0:0<N)(f:Fin D→ℝ→ℝ)(F:∀i,Continuous (f i)){L:ℝ}(L0:0≤L):
    orderedTrace N f L=(∑i,(∫t in (0:ℝ)..L,f i t)^2)/(4*N):=by
  unfold orderedTrace
  simp_rw [order_exact (F _) L0]
  rw [←Finset.sum_div]
  field_simp [show (N:ℝ)≠0 by positivity] <;>ring
#print axioms order_exact
#print axioms trace_exact
end AdS5CFT4.Localization.SphereWilsonTraceOrder

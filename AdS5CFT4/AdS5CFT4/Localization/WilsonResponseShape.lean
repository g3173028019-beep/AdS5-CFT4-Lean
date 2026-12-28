import AdS5CFT4.Localization.WilsonResponseMonotone
/-! Apply the genuine positive-root derivative/limit theorem to the
actual real Wilson observable, not merely its convenient analytic
continuation. Physical Bremsstrahlung identification is the standard
protected near-BPS slope Ward input. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def physicalRemainder(n:ℕ)(x:ℝ):ℝ:=
    2*π^2*circleResponse (circleSU (n+1)) x-coeffSU n*x

theorem actualRemainder(n:ℕ){x:ℝ}(X:0<x):
    physicalRemainder n x=remainder n x:=by
  unfold physicalRemainder
  rw [response_stieltjes n X]
  field_simp [pi_ne_zero]
  <;> ring

theorem actual_all_jets(n m:ℕ){x:ℝ}(X:0<x):
    iteratedDeriv (m+1) (physicalRemainder n) x=(-1:ℝ)^m*grad n m x:=by
  have H:physicalRemainder n=ᶠ[𝓝 x] remainder n:=by
    filter_upwards [lt_mem_nhds X] with y Y
    exact actualRemainder n Y
  rw [Filter.EventuallyEq.iteratedDeriv_eq (m+1) H]
  exact alternating_jet n m X

theorem actual_strict_sign{n:ℕ}(N:0<n)(m:ℕ){x:ℝ}(X:0<x):
    0<(-1:ℝ)^m*iteratedDeriv (m+1) (physicalRemainder n) x:=by
  rw [actual_all_jets n m X,←mul_assoc,←mul_pow]
  simpa using grad_positive N m X

theorem actual_saturates(n:ℕ):Tendsto (physicalRemainder n) atTop (𝓝 (n:ℝ)):=by
  apply (remainder_saturates n).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  exact (actualRemainder n X).symm

theorem actual_bounded{n:ℕ}(N:0<n){x:ℝ}(X:0<x):
    0≤physicalRemainder n x∧physicalRemainder n x<n:=by
  rw [actualRemainder n X]
  exact ⟨remainder_nonneg n X.le,remainder_lt_rank N X.le⟩

#print axioms actual_all_jets
#print axioms actual_saturates
end AdS5CFT4.Localization.WilsonZeros

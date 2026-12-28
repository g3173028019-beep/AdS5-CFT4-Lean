import AdS5CFT4.Perturbative.BassoSlopeSeriesJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Genuine all-coupling response of the Bessel slope. Normalize
the true nonnegative power-series coefficients to a discrete law.
Its measured first and squared moments give a strictly positive
response, not a numerical monotonicity ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Real Filter Set
open scoped Topology
open AdS5CFT4.Localization.ChiralBesselRecurrence AdS5CFT4.Localization.WilsonChiralBessel

def countMean(J:ℕ)(u:ℝ):ℝ:=u*thick (J+1) u/thick J u
def countMoment2(J:ℕ)(u:ℝ):ℝ:=(u^2*thick (J+2) u+u*thick (J+1) u)/thick J u
def countVar(J:ℕ)(u:ℝ):ℝ:=
  (∑'n:ℕ,((n:ℝ)-countMean J u)^2*a J n u)/thick J u

theorem centered_summable(J:ℕ){u:ℝ}(U:0≤u):Summable
    (fun n:ℕ=>((n:ℝ)-countMean J u)^2*a J n u):=by
  have A:Summable (fun n:ℕ=>(n:ℝ)^2*a J n u-2*countMean J u*((n:ℝ)*a J n u)+
      countMean J u^2*a J n u):=
    ((second_moment_summable J U).sub ((first_moment_summable J U).mul_left (2*countMean J u))).add
      ((summable_a J U).mul_left (countMean J u^2))
  apply A.congr
  intro n
  ring

theorem countVar_identity(J:ℕ){u:ℝ}(U:0≤u):countVar J u=countMoment2 J u-countMean J u^2:=by
  let m:=countMean J u
  have E:∀ n:ℕ,((n:ℝ)-m)^2*a J n u=(n:ℝ)^2*a J n u-2*m*((n:ℝ)*a J n u)+m^2*a J n u:=by
    intro n
    ring
  unfold countVar
  change (∑'n:ℕ,((n:ℝ)-m)^2*a J n u)/thick J u=_
  simp_rw [E]
  rw [((second_moment_summable J U).sub ((first_moment_summable J U).mul_left (2*m))).tsum_add
      ((summable_a J U).mul_left (m^2)),
    (second_moment_summable J U).tsum_sub ((first_moment_summable J U).mul_left (2*m)),
    tsum_mul_left,tsum_mul_left,first_moment_sum J U,second_moment_sum J U]
  change ((u^2*thick (J+2) u+u*thick (J+1) u)-2*m*(u*thick (J+1) u)+m^2*thick J u)/thick J u=_
  unfold countMoment2 m countMean
  field_simp [(thick_pos J U).ne']
  <;> ring

theorem countMean_pos(J:ℕ){u:ℝ}(U:0<u):0<countMean J u:=
  div_pos (mul_pos U (thick_pos (J+1) U.le)) (thick_pos J U.le)

theorem countVar_pos(J:ℕ){u:ℝ}(U:0<u):0<countVar J u:=by
  unfold countVar
  apply div_pos _ (thick_pos J U.le)
  apply (centered_summable J U.le).tsum_pos (fun n=>by unfold a;positivity) 0
  have M:=countMean_pos J U
  simp only [Nat.cast_zero,zero_sub,neg_sq]
  exact mul_pos (sq_pos_of_ne_zero M.ne') (by unfold a;positivity)

theorem actual_mean_response(J:ℕ){u:ℝ}(U:0<u):
    HasDerivAt (countMean J) (countVar J u/u) u:=by
  have D:HasDerivAt (countMean J)
      (((1*thick (J+1) u+u*thick (J+2) u)*thick J u-u*thick (J+1) u*thick (J+1) u)/(thick J u)^2) u:=
    ((hasDerivAt_id' u).mul (thick_jet (J+1) U)).div (thick_jet J U) (thick_pos J U.le).ne'
  apply D.congr_deriv
  rw [countVar_identity J U.le]
  unfold countMoment2 countMean
  field_simp [(thick_pos J U.le).ne',U.ne']
  <;> ring

#print axioms countVar_identity
#print axioms countVar_pos
#print axioms actual_mean_response
end AdS5CFT4.Perturbative.Basso

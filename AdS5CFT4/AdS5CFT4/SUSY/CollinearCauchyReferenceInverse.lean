import AdS5CFT4.SUSY.CollinearCauchyStieltjesInverse
import AdS5CFT4.SUSY.CollinearCauchySeriesUniqueness
/-! Injectivity of the actual fixed-coordinate endpoint inversion
moments for arbitrary positive logarithmically integrable densities.
The first Legendre inversion recovers a Stieltjes density, the second
bounded-series inversion recovers all weighted moments, and the
positive compact moment theorem yields exact a.e. density equality.
No finite moment stability, trajectory identification or complete
two-variable dispersive inverse is inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Polynomial Set Filter MeasureTheory MarginalSpin PositiveLightcone CrossedDO ComplexSpin
open scoped Topology Classical

def reflectedPowerSequence:Polynomial.Sequence ℝ where
  elems' n:=(1-X)^n
  degree_eq' n:=by
    rw [Polynomial.degree_pow,degree_sub_eq_right_of_degree_lt (by simp),degree_X]
    simp

def weightedDensity(w:ℝ→ℝ)(r:ℝ):ℝ:=w r*(1-r)

theorem actual_collinear_reference_injective{c:ℝ}{w v:ℝ→ℝ}
    (Q:LogEndpointInput c w)(R:LogEndpointInput c v)
    (H:∀n:ℕ,(∫r,w r*lcRealSeed ((n:ℝ)+1) (1-r) ∂endpointMeasure c)=
       (∫r,v r*lcRealSeed ((n:ℝ)+1) (1-r) ∂endpointMeasure c)):
    w=ᵐ[endpointMeasure c]v:=by
  have E:=actual_stieltjes_power_inverse Q R (actual_stieltjes_inverse Q R H)
  have I:Integrable (weightedDensity w) (endpointMeasure c):=by
    convert actual_reference_power_integrable Q 1 using 1
    funext r;simp [weightedDensity,refPower]
  have J:Integrable (weightedDensity v) (endpointMeasure c):=by
    convert actual_reference_power_integrable R 1 using 1
    funext r;simp [weightedDensity,refPower]
  have S:∀ᵐ r ∂endpointMeasure c,r∈Icc (0:ℝ) 1:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ⟨hr.1.le,(hr.2.trans Q.range.2).le⟩
  have P:∀ᵐ r ∂endpointMeasure c,0≤weightedDensity w r:=by
    filter_upwards [S,Q.positive] with r hr hp
    exact mul_nonneg hp (sub_nonneg.mpr hr.2)
  have B:∀ᵐ r ∂endpointMeasure c,0≤weightedDensity v r:=by
    filter_upwards [S,R.positive] with r hr hp
    exact mul_nonneg hp (sub_nonneg.mpr hr.2)
  have F:weightedDensity w=ᵐ[endpointMeasure c]weightedDensity v:=by
    apply actual_compact_polynomial_basis_determined _ S _ _ I J P B reflectedPowerSequence
    intro n
    have L(u:ℝ→ℝ):(fun r=>weightedDensity u r*(reflectedPowerSequence n).eval r)=refPower u (n+1):=by
      funext r
      change weightedDensity u r*((1-X:ℝ[X])^n).eval r=refPower u (n+1) r
      simp [weightedDensity,refPower,pow_succ]
      ring
    rw [L,L]
    exact E n
  filter_upwards [F,ae_restrict_mem measurableSet_Ioo] with r hr h
  apply mul_right_cancel₀ (show 1-r≠0 by linarith [h.2,Q.range.2])
  exact hr

#print axioms actual_collinear_reference_injective
end AdS5CFT4.SUSY.CollinearCauchy

import AdS5CFT4.Localization.LargeChargeGapHomogeneous
/-! True positive normalized Weyl gap moments and uniform angular
coefficients for all even degrees at arbitrary fixed rank. The
constant 4 is a convenient universal trace-free pointwise bound,
not a large-rank approximation to the angular distribution. -/
noncomputable section
open Real Finset MvPolynomial MeasureTheory
open scoped ENNReal
namespace AdS5CFT4.Localization.LargeChargeGap
open MatrixStein ChiralQuadratic

theorem poly_integrable{N:ℕ}(p:Poly N):
    Integrable (fun x:cartan N↦eval x p) (weylMeasure N):=by
  have M:Measurable (weylWeight:cartan N→ℝ):=by
    rw [show (weylWeight:cartan N→ℝ)=(fun x↦(∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2) from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀'
    (f:=fun x:cartan N↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp M).aemeasurable (by simp)]
  apply (MatrixStein.integrableP (MatrixStein.z N*p)).congr
  filter_upwards with x
  change eval x (MatrixStein.z N*p)=(ENNReal.ofReal (weylWeight x)).toReal*eval x p
  rw [map_mul,MatrixStein.z_eval,ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _)]

theorem gap_eval{N:ℕ}(p:ℕ)(x:cartan N):
    eval x (gapPower N p)=∑i:Fin N,∑j:Fin N,(x i-x j)^(2*p):=by
  unfold gapPower
  simp

theorem Q_eval{N:ℕ}(N0:0<N)(x:cartan N):eval x (Qp N)=Q x:=actual N0 x

theorem gap_square_bound{N:ℕ}(x:cartan N)(i j:Fin N):
    (x i-x j)^2≤4*Q x:=by
  have A:(traceFree x i)^2≤Q x:=single_le_sum (fun k _↦sq_nonneg _) (mem_univ i)
  have B:(traceFree x j)^2≤Q x:=single_le_sum (fun k _↦sq_nonneg _) (mem_univ j)
  have E:x i-x j=traceFree x i-traceFree x j:=by unfold traceFree;ring
  rw [E]
  nlinarith [sq_nonneg (traceFree x i+traceFree x j)]

theorem gap_pointwise{N:ℕ}(p:ℕ)(x:cartan N):
    0≤eval x (gapPower N p) ∧
    eval x (gapPower N p)≤(N:ℝ)^2*4^p*(Q x)^p:=by
  have Qn:0≤Q x:=sum_nonneg (fun _ _↦sq_nonneg _)
  rw [gap_eval]
  simp_rw [pow_mul]
  constructor
  · exact sum_nonneg (fun _ _↦sum_nonneg (fun _ _↦pow_nonneg (sq_nonneg _) _))
  · calc
      _≤∑_i:Fin N,∑_j:Fin N,(4*Q x)^p:=
        sum_le_sum (fun i _↦sum_le_sum (fun j _↦pow_le_pow_left₀ (sq_nonneg _) (gap_square_bound x i j) _))
      _=_:=by simp [mul_pow];ring

theorem angular_bounds{N:ℕ}(N2:1<N)(p:ℕ):
    0≤angularMoment N p ∧ angularMoment N p≤(N:ℝ)^2*4^p:=by
  have V:=Q_positive N2 p
  have Z:0<partition N:=partition_pos N
  unfold angularMoment
  constructor
  · apply div_nonneg _ V.le
    rw [measured]
    exact div_nonneg (integral_nonneg fun x↦(gap_pointwise p x).1) Z.le
  · apply (div_le_iff₀ V).mpr
    have R:W (gapPower N p)≤W (C ((N:ℝ)^2*4^p)*(Qp N)^p):=by
      rw [measured,measured]
      apply div_le_div_of_nonneg_right _ Z.le
      apply integral_mono (poly_integrable _) (poly_integrable _)
      intro x
      simp only [map_mul,map_pow,eval_C,Q_eval (by omega:0<N)]
      exact (gap_pointwise p x).2
    rw [W_Cmul] at R
    exact R
#print axioms angular_bounds
end AdS5CFT4.Localization.LargeChargeGap

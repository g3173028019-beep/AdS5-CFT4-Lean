import AdS5CFT4.Localization.JointHermiteGapMomentLimit
/-! # Genuine finite-rank and planar polynomial tests
Derive the linear extension from actual integrable weighted
moments. This keeps the polynomial envelope argument on genuine
positive integrals rather than extrapolating a formal power series.
-/
noncomputable section
open Real MeasureTheory Finset Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.JointHermite
theorem gap_polynomial_L1(N:ℕ)(P:ℝ[X]):
    Integrable (fun p:ℝ×ℝ↦P.eval (scaledGap N p)*pairKernel N p.1 p.2) plane:=by
  have E(p:ℝ×ℝ):P.eval (scaledGap N p)*pairKernel N p.1 p.2=
      ∑i∈range (P.natDegree+1),P.coeff i*((scaledGap N p)^i*pairKernel N p.1 p.2):=by
    rw [eval_eq_sum_range,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [E]
  exact integrable_finsetSum _ (fun i _↦(gap_power_L1 N i).const_mul _)

theorem gap_polynomial_read(N:ℕ)(P:ℝ[X]):
    gapAverage N P.eval=∑i∈range (P.natDegree+1),P.coeff i*gapAverage N (fun z↦z^i):=by
  have E(p:ℝ×ℝ):P.eval (scaledGap N p)*pairKernel N p.1 p.2=
      ∑i∈range (P.natDegree+1),P.coeff i*((scaledGap N p)^i*pairKernel N p.1 p.2):=by
    rw [eval_eq_sum_range,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  unfold gapAverage
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _↦(gap_power_L1 N i).const_mul _),sum_div]
  simp only [integral_const_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem planar_polynomial_L1(P:ℝ[X]):
    Integrable (fun p:ℝ×ℝ↦P.eval (p.1-p.2)) PlanarGap.plane:=by
  have E(p:ℝ×ℝ):P.eval (p.1-p.2)=∑i∈range (P.natDegree+1),P.coeff i*(p.1-p.2)^i:=by
    rw [eval_eq_sum_range]
  simp_rw [E]
  exact integrable_finsetSum _ (fun i _↦(PlanarGap.gap_power_int i).const_mul _)

theorem planar_polynomial_read(P:ℝ[X]):
    PlanarGap.average P.eval=∑i∈range (P.natDegree+1),P.coeff i*PlanarGap.average (fun z↦z^i):=by
  unfold PlanarGap.average
  have E(p:ℝ×ℝ):P.eval (p.1-p.2)=∑i∈range (P.natDegree+1),P.coeff i*(p.1-p.2)^i:=by
    rw [eval_eq_sum_range]
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _↦(PlanarGap.gap_power_int i).const_mul _)]
  simp only [integral_const_mul]
theorem gap_polynomial_limit(P:ℝ[X]):
    Tendsto (fun n:ℕ↦gapAverage (n+2) P.eval) atTop (𝓝 (PlanarGap.average P.eval)):=by
  simp_rw [gap_polynomial_read,planar_polynomial_read]
  exact tendsto_finsetSum _ (fun i _↦(gap_power_limit i).const_mul (P.coeff i))
#print axioms gap_polynomial_L1
#print axioms gap_polynomial_limit
end AdS5CFT4.Localization.JointHermite

import AdS5CFT4.Protected.TwistTwoChargedCollinear
/-! Measured leading-twist source coefficients after the actual
Cauchy product with (1-z)^-1. No OPE harmonic-sum formula inserted. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Real Finset Filter
open scoped Topology

def sourceMoment(b:Bool)(m:ℕ):ℝ:=∑k∈range (m+1),coeff b k

theorem actual_cauchy_product (b:Bool){z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun n:ℕ=>z^n*sourceMoment b n) (component b z/(1-z)):=by
 have H:Summable (fun n:ℕ=>‖z^n*coeff b n‖):=by
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hz _) (coeff_bounds b _).1)]
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (pow_nonneg hz _) (coeff_bounds b n).1)
    (fun n=>mul_le_mul_of_nonneg_left (coeff_bounds b n).2 (pow_nonneg hz _))
    ((summable_geometric_of_lt_one hz h1).mul_right 2)
 have Q:Summable (fun n:ℕ=>‖z^n‖):=by
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
  exact summable_geometric_of_lt_one hz h1
 have E:=hasSum_sum_range_mul_of_summable_norm H Q
 rw [←measured_collinear_series b hz h1,(hasSum_geometric_of_lt_one hz h1).tsum_eq] at E
 rw [div_eq_mul_inv]
 convert E using 1
 funext n
 unfold sourceMoment
 rw [mul_sum]
 apply sum_congr rfl
 intro k hk
 have K:k≤n:=Nat.lt_succ_iff.mp (mem_range.mp hk)
 calc z^n*coeff b k=z^(k+(n-k))*coeff b k:=by rw [Nat.add_sub_of_le K]
      _=z^k*coeff b k*z^(n-k):=by rw [pow_add];ring

theorem actual_log_moments {z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun n:ℕ=> z^(n+2)*sourceMoment false n) (shape0 z*colLog z):=by
 have E:=(actual_cauchy_product false hz h1).mul_left (z^2)
 convert E using 1
 · funext n;rw [pow_add];ring
 · simp only [shape0,component,weight,Bool.false_eq_true,ite_false,colLog]
   ring

theorem actual_finite_moments {z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun n:ℕ=> -z^(n+2)*sourceMoment true n) (-shape0 z*colConst z):=by
 have E:=(actual_cauchy_product true hz h1).mul_left (-z^2)
 convert E using 1
 · funext n;rw [pow_add];ring
 · simp only [shape0,component,weight,ite_true,colConst]
   ring

#print axioms actual_cauchy_product
#print axioms actual_log_moments
#print axioms actual_finite_moments
end AdS5CFT4.Protected.HighSpin.FiniteOPE

import AdS5CFT4.Localization.DGWBorelFullTransform
import AdS5CFT4.Localization.DGWBorelPhysicalAllOrder
/-! Actual single Borel–Leroy integral after exchanging the literal
positive-axis Matsubara series. This is a genuine absolute-integrability
argument using the globally bounded rational remainder, not a formal
exchange through the finite Taylor disk. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.DGWBorelAllOrder
open DGWRankPolynomial DGWRankBorel DGWRankBorelDictionary MassKernel

def radialMode(n j:ℕ)(s r:ℝ):ℝ:=w 0 r*B n (s*r^2/(p j)^2)/p j

theorem radialMode_bound {n:ℕ}(N:2≤n){s:ℝ}(S:0 ≤ s)(j:ℕ)(r:ℝ):
    |radialMode n j s r|≤(s*remMass n 1/(p j)^3)*w 1 r:=by
  unfold radialMode
  have T:0≤s*r^2/(p j)^2:=by positivity
  rw [show B n (s*r^2/(p j)^2)=rem n 0 (s*r^2/(p j)^2) by rfl,
    rem_step n 0 (by intro E;linarith only [E,T]),first_extract_zero N,zero_add,
    abs_div,abs_of_pos (p_pos j),abs_mul,abs_of_nonneg (w_nn 0 _),abs_mul,abs_of_nonneg T]
  have B:=rem_bound N 1 T
  calc
    _≤w 0 r*(s*r^2/(p j)^2*remMass n 1)/p j:=by gcongr;exact w_nn 0 _
    _=_:=by unfold w;ring

theorem radialMode_int {n:ℕ}(N:2≤n){s:ℝ}(S:0 ≤ s)(j:ℕ):
    Integrable (radialMode n j s) mu:=by
  apply ((w_i 1).const_mul (s*remMass n 1/(p j)^3)).mono'
  · unfold radialMode B
    exact (by fun_prop:Measurable (fun r:ℝ↦w 0 r*((Q n).eval (s*r^2/(p j)^2)/(1+s*r^2/(p j)^2)^(2*n+1))/p j)).aestronglyMeasurable
  · filter_upwards with r
    simpa [Real.norm_eq_abs] using radialMode_bound N S j r

theorem radialNorm_sum {n:ℕ}(N:2≤n){s:ℝ}(S:0 ≤ s):
    Summable (fun j↦∫r,‖radialMode n j s r‖ ∂mu):=by
  have A:Summable (fun j↦(s*remMass n 1*m 1)/(p j)^3):=by
    simpa [div_eq_mul_inv] using (sum_moment (by decide:1<3)).mul_left (s*remMass n 1*m 1)
  apply A.of_nonneg_of_le (fun j↦integral_nonneg (fun _↦norm_nonneg _))
  intro j
  calc
    _≤∫r,(s*remMass n 1/(p j)^3)*w 1 r ∂mu:=by
      apply integral_mono (radialMode_int N S j).norm ((w_i 1).const_mul _)
      intro r;simpa [Real.norm_eq_abs] using radialMode_bound N S j r
    _=_:=by rw [integral_const_mul,m];ring

theorem actual_full_laplace {n:ℕ}(N:2≤n){s:ℝ}(S:0 ≤ s):
    actual n s=(2/sqrt π)*(∫r,w 0 r*fullBorel n (s*r^2) ∂mu):=by
  unfold actual
  have E(j:ℕ):(∫r,w 0 r*B n (s*r^2/(p j)^2) ∂mu)/p j=∫r,radialMode n j s r ∂mu:=by
    unfold radialMode;rw [integral_div]
  simp_rw [E]
  rw [←integral_tsum_of_summable_integral_norm (radialMode_int N S) (radialNorm_sum N S)]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  unfold radialMode fullBorel
  rw [←tsum_mul_left]
  congr 1;funext j;ring

#print axioms radialNorm_sum
#print axioms actual_full_laplace
end AdS5CFT4.Localization.DGWBorelAllOrder

import AdS5CFT4.Localization.DefectBootstrapEdgeMoments
import AdS5CFT4.Localization.DefectBootstrapCrossRatioOrder
/-! Actual termwise half-interval moment comparison, with untruncated
hypergeometric test recovered by genuine dominated convergence. -/
noncomputable section
open Real Set MeasureTheory Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

lemma trunc_bounds{a x:ℝ}(A:1<a)(X:x∈half)(n:ℕ):
    0≤trunc a x n ∧ trunc a x n ≤ H a (1/2):=by
  have B:=H_series A (x:=x) (by rw [abs_of_nonneg X.1.le];linarith [X.2])
  have F:∀k,0≤hc a k*x^k:=fun k=>mul_nonneg (coeff_pos A k).le (pow_nonneg X.1.le _)
  refine ⟨sum_nonneg (fun k _=>F k),?_⟩
  have P:=B.summable.sum_le_tsum (range n) (fun i _=>F i)
  rw [B.tsum_eq] at P
  exact P.trans (H_half_bounds A X.1.le X.2.le).2

theorem trunc_measure_limit{a:ℝ}(A:1<a){w:ℝ→ℝ}(W:Integrable w μ):
    Tendsto (fun n:ℕ=>(∫x,w x*trunc a x n ∂μ)) atTop (𝓝 (∫x,w x*H a x ∂μ)):=by
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun x=>H a (1/2)*|w x|)
  · exact Eventually.of_forall (fun n=>W.aestronglyMeasurable.mul
      ((show Continuous (fun x=>trunc a x n) by unfold trunc;fun_prop).aestronglyMeasurable))
  · exact Eventually.of_forall (fun n=>by
      filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (trunc_bounds A X n).1]
      calc
        _≤|w x| * H a (1/2):=mul_le_mul_of_nonneg_left (trunc_bounds A X n).2 (abs_nonneg _)
        _=_:=by ring)
  · exact W.abs.const_mul _
  · filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    have Hx:|x|<1:=by rw [abs_of_nonneg X.1.le];linarith [X.2]
    exact tendsto_const_nhds.mul ((H_series A Hx).tendsto_sum_nat)

lemma low_shift(a:ℝ)(k:ℕ){x:ℝ}(X:0<x):low a x*x^k=low (a+k) x:=by
  unfold low
  have P:x^(a+k-1)=x^(a-1)*x^k:=by
    rw [←rpow_natCast x k,←rpow_add X]
    congr 1;ring
  rw [P];ring

lemma edge_shift(a:ℝ)(k:ℕ){x:ℝ}(X:0<x):edge3 a x*x^k=edge3 (a+k) x:=by
  unfold edge3
  have P:x^(a+k-2)=x^(a-2)*x^k:=by
    rw [←rpow_natCast x k,←rpow_add X]
    congr 1;ring
  rw [P];ring

lemma low_trunc_measure{a:ℝ}(A:1<a)(n:ℕ):
    (∫x,low a x*trunc a x n ∂μ)=∑k∈range n,hc a k*(∫x,low (a+k) x ∂μ):=by
  have E:∀ᵐx ∂μ,low a x*trunc a x n=∑k∈range n,hc a k*low (a+k) x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    unfold trunc
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [←low_shift a k X.1]
    ring
  have M:∀k∈range n,Integrable (fun x=>hc a k*low (a+k) x) μ:=by
    intro k _
    exact (low_int (by positivity:0<a+k)).const_mul _
  rw [integral_congr_ae E,integral_finsetSum _ M]
  simp only [integral_const_mul]

lemma edge_trunc_measure{a:ℝ}(A:1<a)(n:ℕ):
    (∫x,edge3 a x*trunc a x n ∂μ)=∑k∈range n,hc a k*(∫x,edge3 (a+k) x ∂μ):=by
  have E:∀ᵐx ∂μ,edge3 a x*trunc a x n=∑k∈range n,hc a k*edge3 (a+k) x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    unfold trunc
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [←edge_shift a k X.1]
    ring
  have M:∀k∈range n,Integrable (fun x=>hc a k*edge3 (a+k) x) μ:=by
    intro k _
    exact (edge3_int (by linarith [Nat.cast_nonneg (α:=ℝ) k]:1<a+k)).const_mul _
  rw [integral_congr_ae E,integral_finsetSum _ M]
  simp only [integral_const_mul]

def edgeCap(a:ℝ):ℝ:=12/((a-1)*(a+2))

lemma edge_cap_antitone{a b:ℝ}(A:1<a)(B:a ≤ b):edgeCap b ≤ edgeCap a:=by
  unfold edgeCap
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr <;> linarith

lemma base_comparison{a:ℝ}(A:1<a):
    (∫x,edge3 a x ∂μ)=edgeCap a*(∫x,low a x ∂μ):=by
  rw [edge3_exact A,low_exact (by linarith:0<a)]
  have E:(1/2:ℝ)^a=(1/2:ℝ)^(a-1)*(1/2:ℝ):=by
    calc
      _=(1/2:ℝ)^(a-1+1):=by congr 1;ring
      _=_:=by rw [rpow_add (by norm_num:0<(1/2:ℝ)),rpow_one]
  rw [edgeCap,E]
  field_simp [show a-1≠0 by linarith,show a≠0 by linarith,show a+1≠0 by linarith,show a+2≠0 by linarith]
  <;>ring

theorem measured_edge_compare{a:ℝ}(A:1<a):
    (∫x,edge3 a x*H a x ∂μ)≤edgeCap a*(∫x,low a x*H a x ∂μ):=by
  have L:=trunc_measure_limit A (low_int (by linarith:0<a))
  have E:=trunc_measure_limit A (edge3_int A)
  apply le_of_tendsto_of_tendsto' E (L.const_mul (edgeCap a))
  intro n
  rw [edge_trunc_measure A,low_trunc_measure A,mul_sum]
  apply sum_le_sum
  intro k _
  have N:1<a+k:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have P:=edge_cap_antitone A (show a ≤ a+k by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have G:0≤(∫x,low (a+k) x ∂μ):=by rw [low_exact (by linarith:0<a+k)];positivity
  rw [base_comparison N]
  have J:=mul_le_mul_of_nonneg_right P G
  exact (mul_le_mul_of_nonneg_left J (coeff_pos A k).le).trans_eq (by ring)

#print axioms measured_edge_compare
end AdS5CFT4.Localization.DefectBootstrap

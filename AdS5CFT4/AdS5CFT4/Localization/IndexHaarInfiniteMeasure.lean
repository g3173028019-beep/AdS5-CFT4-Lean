import AdS5CFT4.Localization.IndexHaarInfiniteBound
/-! Actual infinite-winding integrand on the same finite-dimensional
ordinary Haar-Weyl angular domain. Absolute summability of the scalar
coefficients gives a deterministic rank-dependent bound, hence a
genuine fixed-rank dominated limit. Uniform rank control is separate. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset MeasureTheory Filter SchurGas Real
open scoped Topology
noncomputable section

def normalizedWinding {N:ℕ}(i:ℕ)(x:Fin N→ℝ):ℝ:=traceSquare i x/(i+1:ℕ)
def source {N:ℕ}(c:ℕ→ℝ)(i:ℕ)(x:Fin N→ℝ):ℝ:=c i*normalizedWinding i x
def cutSource {N:ℕ}(c:ℕ→ℝ)(K:ℕ)(x:Fin N→ℝ):ℝ:=∑i∈range K,source c i x
def fullSource {N:ℕ}(c:ℕ→ℝ)(x:Fin N→ℝ):ℝ:=∑'i,source c i x
def fullIndex(N:ℕ)(c:ℕ→ℝ):ℝ:=∫x,realDensity x*exp (fullSource c x) ∂angles N

theorem density_nonneg {N:ℕ}(x:Fin N→ℝ):0≤realDensity x:=by unfold realDensity;positivity

theorem density_i(N:ℕ):Integrable (realDensity (N:=N)) (angles N):=by
  apply (moment_integrable (K:=0) (N:=N) (fun i=>Fin.elim0 i)).congr
  filter_upwards with x
  simp [momentIntegrand,Finset.univ_eq_empty]

theorem density_meas(N:ℕ):Measurable (realDensity (N:=N)):=by
  unfold realDensity ordinaryVander
  simp_rw [Matrix.det_vandermonde]
  unfold phase
  fun_prop

theorem traceSquare_bound {N:ℕ}(i:ℕ)(x:Fin N→ℝ):traceSquare i x≤(N:ℝ)^2:=by
  have B:‖IndexHaar.holD (i+1) x‖≤(N:ℝ):=by
    unfold IndexHaar.holD
    calc
      _≤∑j:Fin N,‖phase (x j)^(i+1)‖:=norm_sum_le _ _
      _=_:=by simp [norm_pow,phase_norm]
  unfold traceSquare
  exact pow_le_pow_left₀ (norm_nonneg _) B 2

theorem winding_nonneg {N:ℕ}(i:ℕ)(x:Fin N→ℝ):0≤normalizedWinding i x:=by
  unfold normalizedWinding traceSquare;positivity

theorem winding_bound {N:ℕ}(i:ℕ)(x:Fin N→ℝ):normalizedWinding i x≤(N:ℝ)^2:=by
  unfold normalizedWinding
  have E:1≤((i+1:ℕ):ℝ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i]
  calc
    _≤(N:ℝ)^2/((i+1:ℕ):ℝ):=div_le_div_of_nonneg_right (traceSquare_bound i x) (by positivity)
    _≤_:=div_le_self (by positivity) E

theorem source_norm {N:ℕ}(c:ℕ→ℝ)(i:ℕ)(x:Fin N→ℝ):
    ‖source c i x‖≤(N:ℝ)^2*|c i|:=by
  unfold source
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (winding_nonneg i x)]
  exact (mul_le_mul_of_nonneg_left (winding_bound i x) (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem source_summable {N:ℕ}(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(x:Fin N→ℝ):
    Summable (fun i=>source c i x):=
  (H.mul_left ((N:ℝ)^2)).of_norm_bounded (fun i=>source_norm c i x)

theorem source_meas(N:ℕ)(c:ℕ→ℝ)(i:ℕ):Measurable (source (N:=N) c i):=by
  unfold source normalizedWinding traceSquare IndexHaar.holD phase
  fun_prop

theorem cut_meas(N:ℕ)(c:ℕ→ℝ)(K:ℕ):Measurable (cutSource (N:=N) c K):=by
  unfold cutSource;exact Finset.measurable_sum _ (fun i _=>source_meas _ _ _)

theorem whole_meas(N:ℕ)(c:ℕ→ℝ):Measurable (fullSource (N:=N) c):=
  Measurable.tsum (fun i=>source_meas N c i)

theorem cut_upper {N:ℕ}(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(K:ℕ)(x:Fin N→ℝ):
    |cutSource c K x|≤(N:ℝ)^2*∑'i,|c i|:=by
  unfold cutSource
  have E:|∑i∈range K,source c i x|≤∑i∈range K,(N:ℝ)^2*|c i|:=by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum;intro i _
    exact source_norm c i x
  rw [←mul_sum] at E
  apply E.trans
  exact mul_le_mul_of_nonneg_left (H.sum_le_tsum _ (fun _ _=>abs_nonneg _)) (by positivity)

theorem whole_upper {N:ℕ}(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(x:Fin N→ℝ):
    |fullSource c x|≤(N:ℝ)^2*∑'i,|c i|:=by
  apply le_of_tendsto ((source_summable c H x).hasSum.tendsto_sum_nat.abs)
  exact Eventually.of_forall (fun K=>cut_upper c H K x)

theorem finite_cut_read(N:ℕ)(c:ℕ→ℝ)(K:ℕ):
    finiteIndex N (fun i:Fin K=>c i)=∫x,realDensity x*exp (cutSource c K x) ∂angles N:=by
  unfold finiteIndex cutSource source normalizedWinding
  simp_rw [mul_div_assoc]
  congr 1;ext x
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>c i*(traceSquare i x/((i+1:ℕ):ℝ))) K]

theorem finite_cut_i(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(K:ℕ):
    Integrable (fun x:Fin N→ℝ=>realDensity x*exp (cutSource c K x)) (angles N):=by
  apply ((density_i N).mul_const (exp ((N:ℝ)^2*∑'i,|c i|))).mono'
    ((density_meas N).mul (Real.continuous_exp.measurable.comp (cut_meas N c K))).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg x) (exp_nonneg _))]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_abs_self _).trans (cut_upper c H K x))) (density_nonneg x)

theorem whole_i(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)):
    Integrable (fun x:Fin N→ℝ=>realDensity x*exp (fullSource c x)) (angles N):=by
  apply ((density_i N).mul_const (exp ((N:ℝ)^2*∑'i,|c i|))).mono'
    ((density_meas N).mul (Real.continuous_exp.measurable.comp (whole_meas N c))).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg x) (exp_nonneg _))]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_abs_self _).trans (whole_upper c H x))) (density_nonneg x)

theorem cut_to_full(N:ℕ)(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)):
    Tendsto (fun K:ℕ=>finiteIndex N (fun i:Fin K=>c i)) atTop (𝓝 (fullIndex N c)):=by
  simp_rw [finite_cut_read]
  unfold fullIndex
  apply tendsto_integral_of_dominated_convergence
    (fun x:Fin N→ℝ=>realDensity x*exp ((N:ℝ)^2*∑'i,|c i|))
    (fun K=>((density_meas N).mul (Real.continuous_exp.measurable.comp (cut_meas N c K))).aestronglyMeasurable)
    ((density_i N).mul_const _)
  · intro K
    filter_upwards with x
    simp only [Pi.mul_apply,Function.comp_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg x) (exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_abs_self _).trans (cut_upper c H K x))) (density_nonneg x)
  · filter_upwards with x
    exact (Real.continuous_exp.continuousAt.tendsto.comp ((source_summable c H x).hasSum.tendsto_sum_nat)).const_mul _

#print axioms whole_i
#print axioms cut_to_full
end
end AdS5CFT4.Localization.IndexHaarStable

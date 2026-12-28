import AdS5CFT4.Localization.ProjectiveCrosscapKernel
import AdS5CFT4.Localization.SphereBridgeExponentialBound
/-! A true all-sector positive Gaussian measurement of the
RP^4 localized density, after pulling the weak-coupling scale out
of the equal-holonomy roots. The global domination includes the
unbounded eigenvalue tails and all collisions. -/
open Real Finset MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveCrosscap
open WallRootLimit (rootProd)
def weakWeight {n:ℕ}(σ:ℝ)(m:Fin n→Bool)(x:cartan n):ℝ:=
  qFactor (σ•x)*rootProd (fun i j↦rootScaled σ (x j-x i) (m j) (m i))
def cap(n:ℕ)(x:cartan n):ℝ:=
  ((2*π)⁻¹)^(n.choose 2)*((π+2)^2)^(n.choose 2)*
    exp ((π+2)*((n:ℝ)-1)*∑i,|x i|)
theorem capI(n:ℕ):Integrable (cap n) (gaussianCartan n):=by
  unfold cap
  apply Integrable.const_mul
  simp_rw [Finset.mul_sum]
  exact SphereBridge.cartan_exp_i (fun _↦(π+2)*((n:ℝ)-1))
theorem root_nonneg(σ d:ℝ)(e f:Bool):0≤rootScaled σ d e f:=by
  unfold rootScaled;split <;> positivity
theorem rootprod_nonneg {n:ℕ}(σ:ℝ)(m:Fin n→Bool)(x:cartan n):
    0≤rootProd (fun i j↦rootScaled σ (x j-x i) (m j) (m i)):=by
  unfold rootProd;apply prod_nonneg;intro i _;apply prod_nonneg;intro j _
  exact root_nonneg _ _ _ _
theorem weak_nonneg {n:ℕ}(σ:ℝ)(m:Fin n→Bool)(x:cartan n):0≤weakWeight σ m x:=by
  unfold weakWeight;exact mul_nonneg (qFactor_bound _).1 (rootprod_nonneg σ m x)
theorem q_contX {n:ℕ}:Continuous (qFactor (n:=n)):=by
  unfold qFactor rootProd
  apply continuous_finsetProd _;intro i _
  apply continuous_finsetProd _;intro j _
  exact q_cont.comp (by fun_prop)
theorem root_contX (σ:ℝ)(e f:Bool):Continuous (fun d↦rootScaled σ d e f):=by
  unfold rootScaled
  by_cases H:e=f
  · simp only [H,ite_true]
    by_cases S:σ=0
    · subst σ;simp_rw [same_zero];fun_prop
    · simp_rw [same_at S];fun_prop
  · simp only [H,ite_false];fun_prop
theorem weight_contX {n:ℕ}(σ:ℝ)(m:Fin n→Bool):Continuous (weakWeight σ m):=by
  unfold weakWeight rootProd
  apply Continuous.mul (q_contX.comp (by fun_prop))
  apply continuous_finsetProd _;intro i _
  apply continuous_finsetProd _;intro j _
  exact (root_contX σ (m j) (m i)).comp (by fun_prop)
theorem weight_contScale {n:ℕ}(m:Fin n→Bool)(x:cartan n):
    Continuous (fun σ:ℝ↦weakWeight σ m x):=by
  unfold weakWeight rootProd
  apply Continuous.mul (q_contX.comp (by fun_prop))
  apply continuous_finsetProd _;intro i _
  apply continuous_finsetProd _;intro j _
  exact root_cont (x j-x i) (m j) (m i)
theorem exp_pairs_bound {n:ℕ}(x:cartan n):
    rootProd (fun i j↦exp ((π+2)*|x j-x i|))≤exp ((π+2)*((n:ℝ)-1)*∑i,|x i|):=by
  unfold rootProd
  simp_rw [←exp_sum]
  apply exp_le_exp.mpr
  have H:=BoundaryNeumann.pair_sums (fun i:Fin n↦|x i|)
  rw [mul_assoc,←H,mul_sum]
  apply sum_le_sum;intro i _
  rw [mul_sum]
  apply sum_le_sum;intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub _ _).trans_eq (by ring)
theorem weak_bound {n:ℕ}{σ:ℝ}(S:0<σ)(T:σ≤1)(m:Fin n→Bool)(x:cartan n):
    weakWeight σ m x≤cap n x:=by
  unfold weakWeight cap
  rw [mul_assoc]
  apply mul_le_mul (qFactor_bound _).2 _ (rootprod_nonneg σ m x) (by positivity)
  have R:rootProd (fun i j↦rootScaled σ (x j-x i) (m j) (m i))≤
      rootProd (fun i j↦(π+2)^2*exp ((π+2)*|x j-x i|)):=by
    unfold rootProd
    apply prod_le_prod₀ (fun i _↦prod_nonneg fun j _↦root_nonneg _ _ _ _)
    intro i _;apply prod_le_prod₀ (fun j _↦root_nonneg _ _ _ _)
    intro j _;exact scaled_bound S T _ _ _
  rw [WallRootLimit.product,WallRootLimit.const] at R
  exact R.trans (mul_le_mul_of_nonneg_left (exp_pairs_bound x) (by positivity))
theorem weakI {n:ℕ}{σ:ℝ}(S:0<σ)(T:σ≤1)(m:Fin n→Bool):
    Integrable (weakWeight σ m) (gaussianCartan n):=by
  apply (capI n).mono' (weight_contX σ m).aestronglyMeasurable
  apply ae_of_all;intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (weak_nonneg σ m x)]
  exact weak_bound S T m x
theorem weak_limit {n:ℕ}(m:Fin n→Bool):
    Tendsto (fun σ:ℝ↦∫x,weakWeight σ m x ∂gaussianCartan n) (𝓝[>] (0:ℝ))
      (𝓝 (∫x,weakWeight 0 m x ∂gaussianCartan n)):=by
  apply tendsto_integral_filter_of_dominated_convergence (cap n)
    (Eventually.of_forall (fun σ↦(weight_contX σ m).aestronglyMeasurable)) _ (capI n)
  · exact ae_of_all _ (fun x↦(weight_contScale m x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with σ S T
    apply ae_of_all;intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (weak_nonneg σ m x)]
    exact weak_bound S T.le m x
#print axioms weak_limit
end AdS5CFT4.Localization.ProjectiveCrosscap

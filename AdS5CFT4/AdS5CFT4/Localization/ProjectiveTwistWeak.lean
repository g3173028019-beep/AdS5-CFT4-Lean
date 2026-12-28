import AdS5CFT4.Localization.ProjectiveTwistFactor
import AdS5CFT4.Localization.ClassicalRootMassMeasure
/-! Actual finite-rank charge-conjugation twisted crosscap integral
at weak coupling.  The weak scale-residual is integrated against
the TRUE even/odd Gaussian root measure, not the planar saddle.
Its limit and normalized observable include original unbounded
Gaussian tails; collisions and zero signed eigenvalues are regular. -/
noncomputable section
open Real Finset MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.ProjectiveTwist
open ClassicalRootMass MassLinear
def parity(e:Bool):ℕ:=if e then 1 else 0
theorem parity_le(e:Bool):parity e≤1:=by cases e <;> decide
def scaled {n:ℕ}(σ:ℝ)(e:Bool)(x:cartan n):ℝ:=∏i,residual e (σ*x i)
theorem scaled_nonneg {n:ℕ}(σ:ℝ)(e:Bool)(x:cartan n):0 ≤ scaled σ e x:=by
  unfold scaled;exact prod_nonneg (fun i _↦(residual_pos _ _).le)
theorem scaled_contX {n:ℕ}(σ:ℝ)(e:Bool):Continuous (scaled (n:=n) σ e):=by
  unfold scaled;apply continuous_finsetProd _;intro i _
  exact (residual_cont e).comp (by fun_prop)
theorem scaled_contσ {n:ℕ}(e:Bool)(x:cartan n):Continuous (fun σ↦scaled σ e x):=by
  unfold scaled;apply continuous_finsetProd _;intro i _
  exact (residual_cont e).comp (by fun_prop)
theorem scaled_zero {n:ℕ}(e:Bool)(x:cartan n):scaled 0 e x=residual e 0^n:=by simp [scaled]
theorem scaled_bound {n:ℕ}{σ:ℝ}(S:0≤σ)(T:σ≤1)(e:Bool)(x:cartan n):
    scaled σ e x≤residual e 0^n*exp (π*size x):=by
  unfold scaled
  have H:∏i,residual e (σ*x i)≤∏i,residual e 0*exp (π*|x i|):=by
    apply prod_le_prod₀ (fun i _↦(residual_pos _ _).le)
    intro i _
    apply (uniform_bound e _).trans
    apply mul_le_mul_of_nonneg_left _ (residual_pos _ _).le
    apply exp_le_exp.mpr
    rw [abs_mul,abs_of_nonneg S]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) T) pi_pos.le
  simp_rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←exp_sum,←mul_sum] at H
  exact H
theorem capI (n:ℕ)(e:Bool):
    Integrable (fun x:cartan n↦residual e 0^n*exp (π*size x)) (rootMeasure n (parity e)):=
  (size_exp_root n (parity e) (parity_le e) π).const_mul _
theorem scaledI {n:ℕ}{σ:ℝ}(S:0≤σ)(T:σ≤1)(e:Bool):
    Integrable (scaled (n:=n) σ e) (rootMeasure n (parity e)):=by
  apply (capI n e).mono' (scaled_contX σ e).aestronglyMeasurable
  apply ae_of_all;intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (scaled_nonneg σ e x)]
  exact scaled_bound S T e x
def measured (n:ℕ)(σ:ℝ)(e:Bool):ℝ:=∫x:cartan n,scaled σ e x ∂rootMeasure n (parity e)
theorem weak_limit (n:ℕ)(e:Bool):
    Tendsto (fun σ:ℝ↦measured n σ e) (𝓝[>] (0:ℝ)) (𝓝 (residual e 0^n*rootPartition n (parity e))):=by
  have L:Tendsto (fun σ:ℝ↦measured n σ e) (𝓝[>] (0:ℝ))
      (𝓝 (measured n 0 e)):=by
    unfold measured
    apply tendsto_integral_filter_of_dominated_convergence (fun x↦residual e 0^n*exp (π*size x))
      (Eventually.of_forall (fun σ↦(scaled_contX σ e).aestronglyMeasurable)) _ (capI n e)
    · exact ae_of_all _ (fun x↦(scaled_contσ e x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with σ S T
      apply ae_of_all;intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (scaled_nonneg σ e x)]
      exact scaled_bound (le_of_lt S) T.le e x
  have E:measured n 0 e=residual e 0^n*rootPartition n (parity e):=by
    unfold measured
    simp_rw [scaled_zero]
    rw [show (fun _ : cartan n↦residual e 0^n)=(fun _↦residual e 0^n*(1:ℝ)) by ext;ring,
      integral_const_mul,measure_mass]
  rwa [E] at L
theorem weak_coeff_pos(n:ℕ)(e:Bool):0<residual e 0^n*rootPartition n (parity e):=
  mul_pos (pow_pos (residual_pos _ _) _) (part_pos n _ (parity_le e))
#print axioms weak_limit
end AdS5CFT4.Localization.ProjectiveTwist

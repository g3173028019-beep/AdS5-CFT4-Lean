import AdS5CFT4.Localization.ProjectiveTwistOriginal
import AdS5CFT4.Localization.ProjectiveTwistStrongFactor
/-! Finite rank σ→∞ of the same true twisted crosscap model.
After extracting the common σ per radial eigenvalue, both signs
have a shared limit with absolute radial weight (Laguerre α=0).
The original weak parity measures differ; here the common strong
base is the actual even Weyl Gaussian, with a nonpolynomial |x|
insertion. No planar limit or exchange of limits. -/
noncomputable section
open Real Finset Filter MeasureTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.ProjectiveTwist
open ClassicalRootMass MassLinear BoundaryNeumann
def strongWeight {n:ℕ}(σ:ℝ)(e:Bool)(x:cartan n):ℝ:=∏i,strongFactor σ e (x i)
def absWeight {n:ℕ}(x:cartan n):ℝ:=∏i,2 * |x i|
theorem strong_contX {n:ℕ}(σ:ℝ)(e:Bool):Continuous (strongWeight (n:=n) σ e):=by
  unfold strongWeight strongFactor weight
  apply continuous_finsetProd _;intro i _
  exact (((by fun_prop :Continuous (fun x:cartan n↦(σ*x i)^(2*(if e then 1 else 0:ℕ)))).mul
    ((residual_cont e).comp (by fun_prop))).div_const _)
theorem strong_nonneg {n:ℕ}{σ:ℝ}(S:0<σ)(e:Bool)(x:cartan n):0 ≤ strongWeight σ e x:=by
  unfold strongWeight strongFactor
  exact prod_nonneg (fun i _↦div_nonneg (weight_nonneg _ _) S.le)
theorem strongFactor_le {σ:ℝ}(S:1≤σ)(e:Bool)(x:ℝ):strongFactor σ e x≤(2+2/π)*exp |x| :=by
  have P:0<σ:=zero_lt_one.trans_le S
  have H:strongFactor σ e x-2 * |x| ≤ 2/(π*σ):=(le_abs_self _).trans (strong_bound P e x)
  have T:2/(π*σ)≤2/π:=by
    apply div_le_div_of_nonneg_left (by norm_num) pi_pos
    exact le_mul_of_one_le_right pi_pos.le S
  have D:|x| ≤ exp |x| :=by linarith [add_one_le_exp |x|]
  have E:1≤exp |x| :=one_le_exp_iff.mpr (abs_nonneg _)
  calc
    _≤2 * |x|+2/π:=by linarith
    _≤2*exp |x|+(2/π)*exp |x| :=add_le_add (mul_le_mul_of_nonneg_left D (by norm_num))
      (le_mul_of_one_le_right (by positivity) E)
    _=_:=by ring
theorem strongWeight_bound {n:ℕ}{σ:ℝ}(S:1≤σ)(e:Bool)(x:cartan n):
    strongWeight σ e x≤(2+2/π)^n*exp (size x):=by
  unfold strongWeight
  calc
    _≤∏i,(2+2/π)*exp |x i|:=by
      apply prod_le_prod₀ (fun i _↦div_nonneg (weight_nonneg _ _) (zero_lt_one.trans_le S).le)
      intro i _;exact strongFactor_le S e _
    _=_:=by simp [prod_mul_distrib,←exp_sum,size]
theorem strong_capI(n:ℕ):Integrable (fun x:cartan n↦(2+2/π)^n*exp (size x)) (rootMeasure n 0):=by
  simpa only [one_mul] using (size_exp_root n 0 (by decide) 1).const_mul ((2+2/π)^n)
theorem strong_measured_limit(n:ℕ)(e:Bool):
    Tendsto (fun σ:ℝ↦∫x:cartan n,strongWeight σ e x ∂rootMeasure n 0) atTop
      (𝓝 (∫x:cartan n,absWeight x ∂rootMeasure n 0)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun x↦(2+2/π)^n*exp (size x))
    (Eventually.of_forall (fun σ↦(strong_contX σ e).aestronglyMeasurable)) _ (strong_capI n)
  · apply ae_of_all;intro x
    unfold strongWeight absWeight
    exact tendsto_finsetProd _ (fun i _↦strong_limit e (x i))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with σ S
    apply ae_of_all;intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (strong_nonneg (zero_lt_one.trans_le S) e x)]
    exact strongWeight_bound S e x
theorem strong_raw_scaled {n:ℕ}{σ:ℝ}(S:0<σ)(e:Bool)(x:cartan n):
    raw σ e (σ•x)=σ^(4*n.choose 2+n)*(gweight x*(OrientifoldHermiteParity.parityWeyl 0 x*strongWeight σ e x)):=by
  unfold raw gweight
  rw [halfsq_scale,show -(σ^2*halfsq x)/σ^2=-(halfsq x) by field_simp [S.ne']]
  rw [show (fun i:Fin n↦((σ•x) i)^2)=σ^2•(fun i:Fin n↦(x i)^2) by ext i;simp [Pi.smul_apply,smul_eq_mul,mul_pow]]
  rw [det_scale,mul_pow,←pow_mul,←pow_mul,show 2*(n.choose 2*2)=4*n.choose 2 by omega]
  unfold OrientifoldHermiteParity.parityWeyl strongWeight strongFactor
  simp only [Pi.smul_apply,smul_eq_mul,Nat.mul_zero,pow_zero,prod_const,one_pow,mul_one]
  simp_rw [Finset.prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [pow_add]
  field_simp [S.ne']
  <;>ring
theorem strong_original_scaled {n:ℕ}{σ:ℝ}(S:0<σ)(e:Bool):
    partition n σ e/σ^(2*n^2)=sqrtTwoPi^n*(∫x:cartan n,strongWeight σ e x ∂rootMeasure n 0):=by
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan n))
    (raw (n:=n) σ e) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv,smul_eq_mul] at V
  simp_rw [strong_raw_scaled S,integral_const_mul] at V
  rw [volumeUnit,←measured_root] at V
  unfold partition
  have H:n+(4*n.choose 2+n)=2*n^2:=by
    exact_mod_cast (show ((n+(4*n.choose 2+n):ℕ):ℝ)=((2*n^2:ℕ):ℝ) by simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,BoundaryNeumann.degree];ring)
  rw [←H,pow_add,inv_pow] at *
  field_simp [S.ne'] at V ⊢
  linear_combination -V
theorem strong_original_limit(n:ℕ)(e:Bool):
    Tendsto (fun σ:ℝ↦partition n σ e/σ^(2*n^2)) atTop
      (𝓝 (sqrtTwoPi^n*(∫x:cartan n,absWeight x ∂rootMeasure n 0))):=by
  refine ((strong_measured_limit n e).const_mul (sqrtTwoPi^n)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with σ S
  exact (strong_original_scaled S e).symm
#print axioms strong_measured_limit
#print axioms strong_original_limit
end AdS5CFT4.Localization.ProjectiveTwist

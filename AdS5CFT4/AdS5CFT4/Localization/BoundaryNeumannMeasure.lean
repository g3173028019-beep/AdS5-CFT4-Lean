import AdS5CFT4.Localization.BoundaryNeumannWeyl
import AdS5CFT4.Localization.CartanCameronMartin
/-! Actual Lebesgue Gaussian width and Weyl quotient of the unit
hemisphere.  The full real product is evaluated at every positive
width, not by approximating the sinh by its argument. -/
open MeasureTheory ProbabilityTheory Matrix Finset Real
noncomputable section
namespace AdS5CFT4.Localization.BoundaryNeumann
open WallRootLimit (rootProd)
def gweight {n:ℕ}(x:cartan n):ℝ:=exp (-(halfsq x))
def sqrtTwoPi:ℝ:=sqrt (2*π)
lemma sqtpPos:0<sqrtTwoPi:=by unfold sqrtTwoPi;positivity
theorem densityFactor {n:ℕ}(x:cartan n):
    CartanCameronMartin.den x=sqrtTwoPi⁻¹^n*gweight x:=by
  unfold CartanCameronMartin.den
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const,card_univ,Fintype.card_fin,←exp_sum]
  unfold sqrtTwoPi gweight halfsq
  congr 2
  rw [←Finset.sum_neg_distrib]
  apply sum_congr rfl;intro i _;ring
theorem volumeUnit {n:ℕ}(f:cartan n→ℝ):
    (∫ x,gweight x*f x)=sqrtTwoPi^n*(∫ x,f x ∂gaussianCartan n):=by
  rw [CartanCameronMartin.lebesgue]
  simp_rw [densityFactor,mul_assoc,integral_const_mul]
  rw [inv_pow,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ sqtpPos.ne'),one_mul]
theorem volumeI {n:ℕ}(f:cartan n→ℝ)(F:Integrable f (gaussianCartan n)):
    Integrable (fun x↦gweight x*f x) volume:=by
  rw [CartanCameronMartin.density,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ (fun _↦ENNReal.ofReal_lt_top))] at F
  simp_rw [ENNReal.toReal_ofReal (CartanCameronMartin.nn _),smul_eq_mul,densityFactor,mul_assoc] at F
  apply (F.const_mul (sqrtTwoPi^n)).congr
  filter_upwards with x
  rw [←mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ sqtpPos.ne'),one_mul]
theorem det_scale {n:ℕ}(a:ℝ)(x:cartan n):
    (vandermonde (a•x)).det=a^(n.choose 2)*(vandermonde x).det:=by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  simp_rw [←Finset.filter_lt_eq_Ioi,Pi.smul_apply,smul_eq_mul,←mul_sub]
  exact (WallRootLimit.product (fun _ _ : Fin n↦a) (fun i j↦x j-x i)).trans (by rw [WallRootLimit.const];rfl)
def rawDensity {n:ℕ}(σ t:ℝ)(x:cartan n):ℝ:=
  exp (-(halfsq x)/σ^2)*(vandermonde x).det*hyper t x
def rawPartition (n:ℕ)(σ t:ℝ):ℝ:=(∫ x:cartan n,rawDensity σ t x)/(n.factorial:ℝ)
theorem halfsq_scale {n:ℕ}(a:ℝ)(x:cartan n):
    halfsq (a•x)=a^2*halfsq x:=by
  unfold halfsq
  rw [mul_sum];apply sum_congr rfl;intro i _;simp only [Pi.smul_apply,smul_eq_mul];ring
theorem hyper_scale {n:ℕ}(a t:ℝ)(x:cartan n):hyper t (a•x)=hyper (t*a) x:=by
  unfold hyper rootProd
  apply prod_congr rfl;intro i _;apply prod_congr rfl;intro j _
  simp only [Pi.smul_apply,smul_eq_mul];congr 2;ring
theorem rawScale {n:ℕ}{σ:ℝ}(S:σ≠0)(t:ℝ)(x:cartan n):
    rawDensity σ t (σ•x)=σ^(n.choose 2)*(gweight x*unitPair (fun j↦t*σ*rho n j) x):=by
  unfold rawDensity unitPair
  rw [halfsq_scale,det_scale,hyper_scale,←hyper_alt]
  unfold gweight
  have H:-(σ^2*halfsq x)/σ^2=-(halfsq x):=by field_simp
  rw [H];ring
theorem original_partition (n:ℕ){σ:ℝ}(S:0<σ)(t:ℝ):
    rawPartition n σ t=σ^n*σ^(n.choose 2)*sqrtTwoPi^n*
      exp ((t*σ)^2*(n:ℝ)*((n:ℝ)^2-1)/24)*(t*σ)^(n.choose 2)*normProduct n:=by
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan n))
    (rawDensity (n:=n) σ t) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv] at V
  simp_rw [rawScale S.ne',integral_const_mul] at V
  rw [volumeUnit,pair_exact,rhoNorm,rhoDet] at V
  unfold rawPartition
  rw [show (∫x:cartan n,rawDensity σ t x)=σ^n*(σ^(n.choose 2)*(sqrtTwoPi^n*(↑n.factorial*rexp ((t*σ)^2*↑n*((↑n)^2-1)/24)*((t*σ)^(n.choose 2)*normProduct n)))) by
    rw [V,inv_pow,smul_eq_mul];field_simp]
  field_simp [show (n.factorial:ℝ)≠0 by exact_mod_cast n.factorial_ne_zero]
  <;> ring
#print axioms volumeUnit
#print axioms original_partition
end AdS5CFT4.Localization.BoundaryNeumann

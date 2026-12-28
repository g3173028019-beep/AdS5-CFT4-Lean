import AdS5CFT4.Localization.ResolventKernel
import AdS5CFT4.Localization.DefectTopSaddle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Actual nonpolynomial complex Gaussian integration by parts
An off-real resolvent times any finite monomial has an actual bounded
resolvent factor, and its derivative has a second bounded factor.
All Lebesgue Gaussian products in whole-line integration by parts
are absolutely integrable. -/
open Real Complex MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace AdS5CFT4.Localization.Resolvent

def G(x:ℝ):ℂ:=(Real.exp (-x^2/2):ℝ)
def K(z:ℂ)(p k:ℕ)(x:ℝ):ℂ:=(x:ℂ)^p*G x*(R z x)^k

theorem G_derivative(x:ℝ):HasDerivAt G (-(x:ℂ)*G x) x:=by
  have A:=((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp.ofReal_comp
  unfold G
  convert A using 1
  simp
  ring

theorem K_integrable{z:ℂ}(H:z.im≠0)(p k:ℕ):Integrable (K z p k):=by
  let B:ℝ:=|z.im|⁻¹^k
  have A:=((DefectTopSaddle.gaussL1 p).norm).const_mul B
  have Cg:Continuous G:=by unfold G;fun_prop
  have Cr:Continuous (K z p k):=by
    unfold K
    exact ((Complex.continuous_ofReal.pow p).mul Cg).mul ((R_continuous H).pow k)
  apply A.mono' Cr.aestronglyMeasurable
  filter_upwards with x
  change ‖K z p k x‖≤B*‖x^p*Real.exp (-x^2/2)‖
  rw [K,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,G,Complex.norm_real,←norm_pow,←norm_mul]
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (R_bound H x) k) (norm_nonneg _)

theorem actual_unweighted_stein{z:ℂ}(H:z.im≠0)(p:ℕ):
    (∫x:ℝ,K z (p+1) 1 x)=
      (p:ℂ)*(∫x:ℝ,K z (p-1) 1 x)+(∫x:ℝ,K z p 2 x):=by
  let u:ℝ→ℂ:=fun x↦(x:ℂ)^p*R z x
  let ud:ℝ→ℂ:=fun x↦(p:ℂ)*(x:ℂ)^(p-1)*R z x+(x:ℂ)^p*(R z x)^2
  have U(x:ℝ):HasDerivAt u (ud x) x:=by
    have E:=((hasDerivAt_id' (x:ℂ)).const_sub z).inv (denom_ne H x)
    have A:=(((hasDerivAt_id' (x:ℂ)).pow p).mul E).comp_ofReal
    unfold u ud R
    simpa [mul_assoc,one_div,inv_pow] using A
  have V(x:ℝ):HasDerivAt G (-(x:ℂ)*G x) x:=G_derivative x
  have A(x:ℝ):u x* (-(x:ℂ)*G x) = -K z (p+1) 1 x:=by
    unfold u K
    rw [pow_succ,pow_one];ring
  have B(x:ℝ):ud x*G x=(p:ℂ)*K z (p-1) 1 x+K z p 2 x:=by
    unfold ud K
    rw [pow_one];ring
  have hc (x:ℝ) :u x*G x=K z p 1 x:=by unfold u K;rw [pow_one];ring
  have I:Integrable (fun x↦u x*(-(x:ℂ)*G x)):=by
    simp_rw [A];exact (K_integrable H (p+1) 1).neg
  have J:Integrable (fun x↦ud x*G x):=by
    simp_rw [B];exact ((K_integrable H (p-1) 1).const_mul _).add (K_integrable H p 2)
  have N:Integrable (u*G):=by
    change Integrable (fun x↦u x*G x)
    simp_rw [hc];exact K_integrable H p 1
  have E:=integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _↦U x) (fun x _↦V x) I J N
  simp_rw [A,B] at E
  rw [integral_neg,integral_add ((K_integrable H (p-1) 1).const_mul _) (K_integrable H p 2),integral_const_mul] at E
  exact neg_injective E

def moment(z:ℂ)(p k:ℕ):ℂ:=∫x:ℝ,(x:ℂ)^p*(R z x)^k ∂stdGaussian

theorem moment_from_K(z:ℂ)(p k:ℕ):moment z p k=
    ((sqrt (2*π))⁻¹:ℝ) • (∫x:ℝ,K z p k x):=by
  unfold moment
  rw [integral_gaussianReal_eq_integral_smul (by norm_num:(1:ℝ≥0)≠0),←integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x↦by
    unfold gaussianPDFReal K G
    simp [Complex.real_smul]
    ring)

theorem actual_gaussian_stein{z:ℂ}(H:z.im≠0)(p:ℕ):
    moment z (p+1) 1=(p:ℂ)*moment z (p-1) 1+moment z p 2:=by
  rw [moment_from_K,moment_from_K,moment_from_K,actual_unweighted_stein H]
  simp [Complex.real_smul]
  ring

#print axioms actual_unweighted_stein
#print axioms actual_gaussian_stein
end AdS5CFT4.Localization.Resolvent

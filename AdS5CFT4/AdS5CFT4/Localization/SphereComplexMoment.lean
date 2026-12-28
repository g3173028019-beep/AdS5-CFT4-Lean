import AdS5CFT4.Localization.SphereComplexGaussian
/-! # Actual arbitrary local-charge moment with a Gaussian Wilson exponential
The holomorphic local variable Y=b(iU+V) has zero self contraction.
Expand its true finite polynomial, integrate each real-product
Gaussian term with its complex source, and independently compute
the complex source derivative of the exact joint transform. This
gives the complete finite moment for each integer charge J, rather
than assuming a formal mixed Wick contraction. This is the Abelian
colour-coordinate building block for the localized two-matrix model.
-/
open Complex MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereComplexMoment
open SphereComplexGaussian
open SphereGaussianPair (μ)

def atomMoment(z:ℂ)(n:ℕ):ℂ:=∫u:ℝ,(u:ℂ)^n*Complex.exp (z*(u:ℂ)) ∂stdGaussian
def coeff(b:ℝ)(n j:ℕ):ℂ:=(n.choose j:ℂ)*(Complex.I*(b:ℂ))^j*(b:ℂ)^(n-j)
def summand(a b:ℝ)(r:ℂ)(n j:ℕ)(p:ℝ×ℝ):ℂ:=
  coeff b n j*(((p.1:ℂ)^j*Complex.exp ((r*(a:ℂ))*(p.1:ℂ)))*(p.2:ℂ)^(n-j))

theorem summand_i(a b:ℝ)(r:ℂ)(n j:ℕ):Integrable (summand a b r n j) μ:=by
  have I:Integrable (fun u:ℝ ↦(u:ℂ)^j*Complex.exp ((r*(a:ℂ))*(u:ℂ))) stdGaussian:=atom_i _ _
  have J:Integrable (fun u:ℝ ↦(u:ℂ)^(n-j)) stdGaussian:=by simpa using atom_i 0 (n-j)
  have H:Integrable (fun p:ℝ×ℝ ↦((p.1:ℂ)^j*Complex.exp ((r*(a:ℂ))*(p.1:ℂ)))*(p.2:ℂ)^(n-j)) μ:=
    I.mul_prod J
  exact H.const_mul (coeff b n j)

theorem summand_int(a b:ℝ)(r:ℂ)(n j:ℕ):
    (∫p,summand a b r n j p ∂μ)=coeff b n j*atomMoment (r*(a:ℂ)) j*atomMoment 0 (n-j):=by
  unfold summand atomMoment
  simp only [zero_mul,Complex.exp_zero,mul_one]
  rw [integral_const_mul,integral_prod_mul (μ:=stdGaussian) (ν:=stdGaussian)
    (fun u:ℝ ↦(u:ℂ)^j*Complex.exp ((r*(a:ℂ))*(u:ℂ))) (fun v:ℝ ↦(v:ℂ)^(n-j))]
  ring

def localMoment(a b:ℝ)(r:ℂ)(n:ℕ):ℂ:=∫p:ℝ×ℝ,(Y b p)^n*Complex.exp (r*X a p) ∂μ

theorem expansion(a b:ℝ)(r:ℂ)(n:ℕ)(p:ℝ×ℝ):
    (Y b p)^n*Complex.exp (r*X a p)=∑j∈range (n+1),summand a b r n j p:=by
  have E:Y b p=(Complex.I*(b:ℂ))*(p.1:ℂ)+(b:ℂ)*(p.2:ℂ):=by unfold Y;ring
  rw [E,add_pow,sum_mul]
  apply sum_congr rfl
  intro j _
  unfold summand coeff X
  simp only [mul_pow,←mul_assoc]
  ring

theorem actual_integrable(a b:ℝ)(r:ℂ)(n:ℕ):
    Integrable (fun p:ℝ×ℝ ↦(Y b p)^n*Complex.exp (r*X a p)) μ:=by
  simp_rw [expansion]
  exact integrable_finsetSum _ (fun j _ ↦summand_i a b r n j)

theorem moment_expansion(a b:ℝ)(r:ℂ)(n:ℕ):
    localMoment a b r n=∑j∈range (n+1),coeff b n j*atomMoment (r*(a:ℂ)) j*atomMoment 0 (n-j):=by
  unfold localMoment
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun j _ ↦summand_i a b r n j)]
  simp_rw [summand_int]

def uSource(a b:ℝ)(r s:ℂ):ℂ:=atom (r*(a:ℂ)+(Complex.I*(b:ℂ))*s)
def vSource(b:ℝ)(s:ℂ):ℂ:=atom ((b:ℂ)*s)

theorem u_smooth(a b:ℝ)(r:ℂ)(n:ℕ):ContDiff ℂ n (uSource a b r):=by
  have H:uSource a b r=fun s ↦Complex.exp ((r*(a:ℂ)+(Complex.I*(b:ℂ))*s)^2/2):=by
    funext s
    exact atom_value _
  rw [H]
  fun_prop

theorem v_smooth(b:ℝ)(n:ℕ):ContDiff ℂ n (vSource b):=by
  have H:vSource b=fun s ↦Complex.exp (((b:ℂ)*s)^2/2):=by
    funext s
    exact atom_value _
  rw [H]
  fun_prop

theorem u_deriv_zero(a b:ℝ)(r:ℂ)(n:ℕ):
    iteratedDeriv n (uSource a b r) 0=(Complex.I*(b:ℂ))^n*atomMoment (r*(a:ℂ)) n:=by
  have H:ContDiff ℂ n (fun z ↦atom (r*(a:ℂ)+z)):=(atom_smooth n).comp (by fun_prop)
  unfold uSource
  rw [iteratedDeriv_comp_const_mul H,iteratedDeriv_comp_const_add]
  simp only [mul_zero,add_zero]
  rw [atom_deriv,atomMoment]

theorem v_deriv_zero(b:ℝ)(n:ℕ):
    iteratedDeriv n (vSource b) 0=(b:ℂ)^n*atomMoment 0 n:=by
  unfold vSource
  rw [iteratedDeriv_comp_const_mul (atom_smooth n)]
  simp only [mul_zero]
  rw [atom_deriv,atomMoment]

theorem product(a b:ℝ)(r:ℂ):joint a b r=fun s ↦uSource a b r s*vSource b s:=by
  funext s
  rw [factored]
  unfold uSource vSource
  congr 2 <;>ring

theorem derivative_is_moment(a b:ℝ)(r:ℂ)(n:ℕ):
    iteratedDeriv n (joint a b r) 0=localMoment a b r n:=by
  rw [product,iteratedDeriv_fun_mul (u_smooth a b r n).contDiffAt (v_smooth b n).contDiffAt,moment_expansion]
  apply sum_congr rfl
  intro j _
  rw [u_deriv_zero,v_deriv_zero]
  unfold coeff
  ring

theorem true_mixed_moment(a b:ℝ)(r:ℂ)(n:ℕ):
    localMoment a b r n=(Complex.I*(a:ℂ)*(b:ℂ)*r)^n*Complex.exp ((r*(a:ℂ))^2/2):=by
  rw [←derivative_is_moment]
  have H:joint a b r=fun s ↦Complex.exp ((r*(a:ℂ))^2/2)*Complex.exp ((Complex.I*(a:ℂ)*(b:ℂ)*r)*s):=by
    funext s
    rw [true_joint,Complex.exp_add]
  rw [H,iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp
  ring

theorem no_self_contractions(a b:ℝ){n:ℕ}(N:0<n):
    (∫p:ℝ×ℝ,(Y b p)^n ∂μ)=0:=by
  have H:=true_mixed_moment a b 0 n
  rw [localMoment] at H
  simpa [zero_pow N.ne'] using H

#print axioms derivative_is_moment
#print axioms true_mixed_moment
#print axioms no_self_contractions
end AdS5CFT4.Localization.SphereComplexMoment

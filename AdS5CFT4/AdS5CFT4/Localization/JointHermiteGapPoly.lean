import AdS5CFT4.Localization.JointHermitePositive
import AdS5CFT4.Localization.DGWThreeGapMeasure
/-! # Actual all-rank Hermite gap polynomial
Set z=x−y and c=x+y. The independently verified two-eigenvalue
kernel is a finite bivariate polynomial in these real coordinates.
Integrate the complete c dependence using its actual finite Gaussian
moments, coefficient by coefficient. This is an exact polynomial
representation of the actual pair density, not fitted to a
finite series or an assumed Jacobi-kernel equality.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
namespace AdS5CFT4.Localization.JointHermite
open WilsonMultiplicative HermiteKernel
abbrev P2:=MvPolynomial (Fin 2) ℝ
def HP(i:ℕ)(v:P2):P2:=(hermiteR i).eval₂ MvPolynomial.C v
theorem eval_HP(i:ℕ)(v:P2)(a:Fin 2→ℝ):
    MvPolynomial.eval a (HP i v)=hfun i (MvPolynomial.eval a v):=by
  unfold HP hfun
  generalize hermiteR i=p
  induction p using Polynomial.induction_on' with
  | add p q P Q=>simp [Polynomial.eval₂_add,Polynomial.eval_add,P,Q]
  | monomial n c=>simp [Polynomial.eval₂_monomial,Polynomial.eval_monomial]
def KP(N:ℕ)(v w:P2):P2:=∑i:Fin N,HP i v*HP i w*MvPolynomial.C (1/(i.val.factorial:ℝ))
theorem eval_KP(N:ℕ)(v w:P2)(a:Fin 2→ℝ):
    MvPolynomial.eval a (KP N v w)=kernel N (MvPolynomial.eval a v) (MvPolynomial.eval a w):=by
  rw [KP,map_sum,kernel_fin]
  simp only [map_mul,eval_HP,MvPolynomial.eval_C]
  apply sum_congr rfl
  intro i _
  ring
def xP:P2:=(MvPolynomial.X 1+MvPolynomial.X 0)*MvPolynomial.C (1/2)
def yP:P2:=(MvPolynomial.X 1-MvPolynomial.X 0)*MvPolynomial.C (1/2)
def gapBivariate(N:ℕ):P2:=KP N xP xP*KP N yP yP-(KP N xP yP)^2
theorem eval_xP(z c:ℝ):MvPolynomial.eval ![z,c] xP=(c+z)/2:=by simp [xP];ring
theorem eval_yP(z c:ℝ):MvPolynomial.eval ![z,c] yP=(c-z)/2:=by simp [yP];ring
theorem actual_bivariate(N:ℕ)(z c:ℝ):
    MvPolynomial.eval ![z,c] (gapBivariate N)=pairKernel N ((c+z)/2) ((c-z)/2):=by
  unfold gapBivariate pairKernel
  simp only [map_mul,map_sub,map_pow,eval_KP,eval_xP,eval_yP]

theorem eval_mono(d:Fin 2→₀ℕ)(a z c:ℝ):
    MvPolynomial.eval ![z,c] (MvPolynomial.monomial d a)=a*z^(d 0)*c^(d 1):=by
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _↦pow_zero _),Fin.prod_univ_two]
  simp
  ring
theorem eval_expansion(p:P2)(z c:ℝ):
    MvPolynomial.eval ![z,c] p=∑d∈p.support,p.coeff d*z^(d 0)*c^(d 1):=by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,eval_mono]
def momentLower(p:P2):Polynomial ℝ:=
  ∑d∈p.support,Polynomial.C (p.coeff d*(∫c:ℝ,c^(d 1) ∂gaussianReal 0 2))*Polynomial.X^(d 0)
theorem integrate_coeff(p:P2)(z:ℝ):
    (momentLower p).eval z=∫c:ℝ,MvPolynomial.eval ![z,c] p ∂gaussianReal 0 2:=by
  rw [momentLower,Polynomial.eval_finsetSum]
  simp_rw [eval_expansion]
  rw [integral_finsetSum _ (fun d _↦(DGWThreeGap.power_integrable 2 (d 1)).const_mul (p.coeff d*z^(d 0)))]
  simp only [integral_const_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  apply sum_congr rfl
  intro d _
  ring
def gapPolynomial(N:ℕ):Polynomial ℝ:=momentLower (gapBivariate N)
theorem actual_gap_polynomial(N:ℕ)(z:ℝ):
    (gapPolynomial N).eval z=∫c:ℝ,pairKernel N ((c+z)/2) ((c-z)/2) ∂gaussianReal 0 2:=by
  unfold gapPolynomial
  rw [integrate_coeff]
  simp_rw [actual_bivariate]
theorem gap_polynomial_nonnegative(N:ℕ)(z:ℝ):0≤(gapPolynomial N).eval z:=by
  rw [actual_gap_polynomial]
  exact integral_nonneg (fun _↦pair_nonnegative _ _ _)
theorem gap_polynomial_even(N:ℕ)(z:ℝ):(gapPolynomial N).eval (-z)=(gapPolynomial N).eval z:=by
  rw [actual_gap_polynomial,actual_gap_polynomial]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun c↦by
    change pairKernel N ((c + -z)/2) ((c - -z)/2)=pairKernel N ((c+z)/2) ((c-z)/2)
    rw [show (c + -z)/2=(c-z)/2 by ring,show (c - -z)/2=(c+z)/2 by ring,pair_symmetric N])
theorem gap_polynomial_zero(N:ℕ):(gapPolynomial N).eval 0=0:=by
  simp [actual_gap_polynomial,pair_diagonal]
#print axioms actual_bivariate
#print axioms integrate_coeff
#print axioms gap_polynomial_nonnegative
#print axioms gap_polynomial_even
end AdS5CFT4.Localization.JointHermite

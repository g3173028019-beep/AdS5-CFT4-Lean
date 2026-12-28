import AdS5CFT4.Localization.JointHermitePositive
/-! # Polynomially weighted genuine Hermite projection
In particular the original exchange term has one-body marginals
exactly equal to the diagonal kernel, not a conjectured asymptotic
decorrelation. This controls the relative exchange weight by 1/N.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace AdS5CFT4.Localization.JointHermite
open WilsonMultiplicative HermiteKernel
abbrev plane:=stdGaussian.prod stdGaussian
def directKernel(N:ℕ)(p:ℝ×ℝ):ℝ:=kernel N p.1 p.1*kernel N p.2 p.2
def exchangeKernel(N:ℕ)(p:ℝ×ℝ):ℝ:=(kernel N p.1 p.2)^2
theorem exchange_sum(N:ℕ)(f:ℝ×ℝ→ℝ)(p:ℝ×ℝ):
    f p*exchangeKernel N p=∑a:Fin N,∑b:Fin N,f p*orbitalPair a b p.1*orbitalPair b a p.2:=by
  unfold exchangeKernel
  rw [kernel_fin,pow_two,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  unfold orbitalPair
  ring
theorem exchange_integrable(N:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible N f):
    Integrable (fun p↦f p*exchangeKernel N p) plane:=by
  simp_rw [exchange_sum]
  exact integrable_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦F a b b a))
theorem direct_integrable(N:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible N f):
    Integrable (fun p↦f p*directKernel N p) plane:=by
  apply ((joint_product_integrable N f F).add (exchange_integrable N f F)).congr
  exact Filter.Eventually.of_forall (fun p↦by
    change f p*pairKernel N p.1 p.2+f p*exchangeKernel N p=f p*directKernel N p
    unfold pairKernel exchangeKernel directKernel
    ring)
theorem monomial_admissible(N r s:ℕ)(u v:ℝ):
    jointAdmissible N (fun p:ℝ×ℝ↦(u*p.1)^r*(v*p.2)^s):=by
  intro a b c d
  apply (((weighted_orbital_integrable a b r).const_mul (u^r)).mul_prod
    ((weighted_orbital_integrable c d s).const_mul (v^s))).congr
  exact Filter.Eventually.of_forall (fun p↦by simp only [mul_pow];ring)
theorem diag_nonnegative(N:ℕ)(x:ℝ):0≤kernel N x x:=by
  rw [kernel_gram]
  exact sum_nonneg (fun i _↦mul_self_nonneg _)
theorem diag_expand(N:ℕ)(x:ℝ):kernel N x x=∑a:Fin N,orbitalPair a a x:=by
  rw [kernel_fin]
  rfl
theorem diag_power_integrable(N d:ℕ)(u:ℝ):
    Integrable (fun x:ℝ↦(u*x)^d*kernel N x x) stdGaussian:=by
  simp_rw [diag_expand,mul_sum]
  apply integrable_finsetSum
  intro a _
  apply ((weighted_orbital_integrable a a d).const_mul (u^d)).congr
  exact Filter.Eventually.of_forall (fun x↦by simp only [mul_pow];ring)
theorem diag_mass(N:ℕ):(∫x:ℝ,kernel N x x ∂stdGaussian)=N:=by
  simp_rw [diag_expand]
  rw [integral_finsetSum _ (fun a _↦orbital_integrable a a)]
  simp [orbital_integral]
theorem projection_x(N:ℕ)(x:ℝ)(h:ℝ):
    (∫y:ℝ,h*exchangeKernel N (x,y) ∂stdGaussian)=h*kernel N x x:=by
  have E(y:ℝ):h*exchangeKernel N (x,y)=∑a:Fin N,∑b:Fin N,(h*orbitalPair a b x)*orbitalPair b a y:=
    exchange_sum N (fun _↦h) (x,y)
  simp_rw [E]
  rw [integral_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦(orbital_integrable b a).const_mul _))]
  simp_rw [integral_finsetSum _ (fun b _↦(orbital_integrable b _).const_mul _),integral_const_mul,orbital_integral]
  simp only [mul_ite,mul_one,mul_zero]
  have T(a:Fin N):(∑b:Fin N,if b=a then h*orbitalPair a b x else 0)=h*orbitalPair a a x:=by simp
  simp_rw [T,←mul_sum,←diag_expand]
theorem exchange_power_x(N d:ℕ)(u:ℝ):
    (∫p:ℝ×ℝ,(u*p.1)^d*exchangeKernel N p ∂plane)=∫x:ℝ,(u*x)^d*kernel N x x ∂stdGaussian:=by
  have F:=monomial_admissible N d 0 u 0
  have I:Integrable (fun p:ℝ×ℝ↦(u*p.1)^d*exchangeKernel N p) plane:=by
    simpa using exchange_integrable N _ F
  rw [integral_prod _ I]
  simp_rw [projection_x]
theorem exchange_power_y(N d:ℕ)(u:ℝ):
    (∫p:ℝ×ℝ,(u*p.2)^d*exchangeKernel N p ∂plane)=∫x:ℝ,(u*x)^d*kernel N x x ∂stdGaussian:=by
  have F:=monomial_admissible N 0 d 0 u
  have I:Integrable (fun p:ℝ×ℝ↦(u*p.2)^d*exchangeKernel N p) plane:=by
    simpa using exchange_integrable N _ F
  rw [integral_prod_symm _ I]
  have E(x y:ℝ):exchangeKernel N (x,y)=exchangeKernel N (y,x):=by
    unfold exchangeKernel
    rw [kernel_symmetric N x y]
  simp_rw [E,projection_x]
theorem direct_power(N r s:ℕ)(u v:ℝ):
    (∫p:ℝ×ℝ,(u*p.1)^r*(v*p.2)^s*directKernel N p ∂plane)=
      (∫x:ℝ,(u*x)^r*kernel N x x ∂stdGaussian)*(∫y:ℝ,(v*y)^s*kernel N y y ∂stdGaussian):=by
  rw [←integral_prod_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p↦by unfold directKernel;ring)
#print axioms projection_x
#print axioms exchange_power_x
#print axioms exchange_power_y
#print axioms direct_power
end AdS5CFT4.Localization.JointHermite

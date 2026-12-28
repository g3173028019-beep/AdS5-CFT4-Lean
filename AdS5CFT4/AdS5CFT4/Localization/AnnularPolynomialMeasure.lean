import AdS5CFT4.Localization.AnnularHermiteLaurent
/-! # Arbitrary fixed finite polynomials
The measured traces of finite real polynomial tests are not normalized
by N. Bilinearity of the actual connected covariance follows from
finite sums of integrable original eigenvalue polynomials. The exact
rank limit extends to any fixed coefficients by finite summation. -/
noncomputable section
open MeasureTheory Finset Filter LaurentPolynomial
open scoped Topology
namespace AdS5CFT4.Localization.Annular

def polynomialTest(D:ℕ)(a:ℕ→ℝ)(x:ℝ):ℝ:=∑p∈range D,a p*x^p

def tracePolynomial(N D:ℕ)(a:ℕ→ℝ)(x:cartan N):ℝ:=
    ∑p∈range D,a p*tracePower N p x

theorem trace_polynomial_actual(N D:ℕ)(a:ℕ→ℝ)(x:cartan N):
    tracePolynomial N D a x=∑i:Fin N,polynomialTest D a (JointHermite.scale N*x i):=by
  unfold tracePolynomial polynomialTest tracePower
  simp_rw [mul_sum]
  rw [sum_comm]

theorem polynomial_trace_integrable(n D:ℕ)(a:ℕ→ℝ):
    Integrable (tracePolynomial (n+2) D a) (weylMeasure (n+2)):=
  integrable_finsetSum _ (fun i _↦(trace_integrable n i).const_mul (a i))

theorem trace_product_integrable(n p q:ℕ):
    Integrable (fun x↦tracePower (n+2) p x*tracePower (n+2) q x) (weylMeasure (n+2)):=by
  have H:∀(i:Fin (n+2))(j:Fin (n+1)),Integrable (fun x:cartan (n+2)↦mixedTest (n+2) p q (x i,x (i.succAbove j))) (weylMeasure (n+2)):=
    fun i j↦JointHermite.marked_integrable n _ (JointHermite.monomial_admissible _ p q (JointHermite.scale (n+2)) (JointHermite.scale (n+2))) i j
  have K:=integrable_finsetSum (univ:Finset (Fin (n+2))) (fun i _↦integrable_finsetSum (univ:Finset (Fin (n+1))) (fun j _↦H i j))
  exact ((trace_integrable n (p+q)).add K).congr (Eventually.of_forall (fun x↦(trace_product_split n p q x).symm))

def polynomialMean(n D:ℕ)(a:ℕ→ℝ):ℝ:=
    (∫x,tracePolynomial (n+2) D a x ∂weylMeasure (n+2))/partition (n+2)

def polynomialConnected(n D:ℕ)(a b:ℕ→ℝ):ℝ:=
    (∫x,tracePolynomial (n+2) D a x*tracePolynomial (n+2) D b x ∂weylMeasure (n+2))/partition (n+2)-
      polynomialMean n D a*polynomialMean n D b

theorem polynomial_mean_linear(n D:ℕ)(a:ℕ→ℝ):
    polynomialMean n D a=∑p∈range D,a p*mean n p:=by
  unfold polynomialMean tracePolynomial
  rw [integral_finsetSum (range D) (fun p _↦(trace_integrable n p).const_mul (a p)),sum_div]
  simp_rw [integral_const_mul,mean,mul_div_assoc]

theorem polynomial_connected_linear(n D:ℕ)(a b:ℕ→ℝ):
    polynomialConnected n D a b=∑p∈range D,∑q∈range D,a p*b q*connected n p q:=by
  unfold polynomialConnected
  rw [polynomial_mean_linear,polynomial_mean_linear]
  have E(x:cartan (n+2)):tracePolynomial (n+2) D a x*tracePolynomial (n+2) D b x=
      ∑p∈range D,∑q∈range D,a p*b q*(tracePower (n+2) p x*tracePower (n+2) q x):=by
    unfold tracePolynomial
    rw [sum_mul]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    ring
  simp_rw [E]
  rw [integral_finsetSum (range D) (fun p _↦integrable_finsetSum (range D) (fun q _↦
    (trace_product_integrable n p q).const_mul (a p*b q)))]
  simp_rw [integral_finsetSum (range D) (fun q _↦(trace_product_integrable n _ q).const_mul _),integral_const_mul,sum_div]
  rw [sum_mul]
  simp_rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  unfold connected
  ring

def polynomialLaurent(D:ℕ)(a:ℕ→ℝ):LaurentPolynomial ℝ:=
    ∑p∈range D,C (a p)*circleVariable^p

theorem laurent_poly_coeff(D:ℕ)(a:ℕ→ℝ)(d:ℤ):
    (polynomialLaurent D a).coeff d=∑p∈range D,a p*(circleVariable^p).coeff d:=by
  unfold polynomialLaurent
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ,sum_range_succ]
    rw [AddMonoidAlgebra.coeff_add]
    change (∑p∈range D,C (a p)*circleVariable^p).coeff d+(C (a D)*circleVariable^D).coeff d=_
    rw [ih]
    congr 1
    unfold LaurentPolynomial.C
    -- constant Laurent monomial, evaluated at its original shifted index
    have E:((AddMonoidAlgebra.single 0 (a D):LaurentPolynomial ℝ)*circleVariable^D).coeff (0+d)=
        a D*(circleVariable^D).coeff d:=AddMonoidAlgebra.coeff_single_mul_add _ _ _ _
    simpa using E

theorem annular_extended(D p q:ℕ)(P:p≤D):
    annularCoefficient p q=∑k∈range D,((k:ℝ)+1)*(circleVariable^p).coeff (k+1:ℕ)*(circleVariable^q).coeff (k+1:ℕ):=by
  unfold annularCoefficient
  apply sum_subset (range_mono P)
  intro k K J
  have L:p≤k:=by simpa using J
  rw [←walk_coeff,walk_band p _ (Or.inl (by omega)),mul_zero,zero_mul]

theorem polynomial_annular_limit(D:ℕ)(a b:ℕ→ℝ):
    Tendsto (fun n:ℕ↦polynomialConnected n D a b) atTop
      (𝓝 (∑k∈range D,((k:ℝ)+1)*(polynomialLaurent D a).coeff (k+1:ℕ)*
        (polynomialLaurent D b).coeff (k+1:ℕ))) := by
  have H:Tendsto (fun n:ℕ↦polynomialConnected n D a b) atTop
      (𝓝 (∑p∈range D,∑q∈range D,a p*b q*annularCoefficient p q)):=by
    simp_rw [polynomial_connected_linear]
    exact tendsto_finsetSum _ (fun p _↦tendsto_finsetSum _ (fun q _↦(measured_annular_limit p q).const_mul _))
  have E:(∑p∈range D,∑q∈range D,a p*b q*annularCoefficient p q)=
      ∑k∈range D,((k:ℝ)+1)*(polynomialLaurent D a).coeff (k+1:ℕ)*(polynomialLaurent D b).coeff (k+1:ℕ):=by
    have K:(∑p∈range D,∑q∈range D,a p*b q*annularCoefficient p q)=
        ∑p∈range D,∑q∈range D,∑k∈range D,a p*b q*
          (((k:ℝ)+1)*(circleVariable^p).coeff (k+1:ℕ)*(circleVariable^q).coeff (k+1:ℕ)):=by
      apply sum_congr rfl
      intro p P
      apply sum_congr rfl
      intro q _
      rw [annular_extended D p q (mem_range.mp P).le,mul_sum]
    rw [K]
    -- Move the common Laurent index outside both finite polynomial sums.
    rw [show (∑p∈range D,∑q∈range D,∑k∈range D,a p*b q*
          (((k:ℝ)+1)*(circleVariable^p).coeff (k+1:ℕ)*(circleVariable^q).coeff (k+1:ℕ)))=
        ∑k∈range D,∑p∈range D,∑q∈range D,a p*b q*
          (((k:ℝ)+1)*(circleVariable^p).coeff (k+1:ℕ)*(circleVariable^q).coeff (k+1:ℕ)) by
      calc
        _=∑p∈range D,∑k∈range D,∑q∈range D,a p*b q*
          (((k:ℝ)+1)*(circleVariable^p).coeff (k+1:ℕ)*(circleVariable^q).coeff (k+1:ℕ)):=by
          apply sum_congr rfl
          intro p _
          exact sum_comm
        _=_:=sum_comm]
    apply sum_congr rfl
    intro k _
    rw [laurent_poly_coeff,laurent_poly_coeff]
    have J:((k:ℝ)+1)*(∑p∈range D,a p*(circleVariable^p).coeff (k+1:ℕ))=
        ∑p∈range D,((k:ℝ)+1)*(a p*(circleVariable^p).coeff (k+1:ℕ)):=mul_sum ..
    rw [J,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  rw [E] at H
  exact H

#print axioms polynomial_connected_linear
#print axioms polynomial_annular_limit
end AdS5CFT4.Localization.Annular

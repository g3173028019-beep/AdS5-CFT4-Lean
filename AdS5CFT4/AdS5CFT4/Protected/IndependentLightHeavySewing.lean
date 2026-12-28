import AdS5CFT4.Protected.IndependentLightCommutatorSum
/-! The heavy color matrix may itself contain arbitrary
holomorphic polynomials. Both repeated original Gaussian
integrals exist, and the light contraction may be performed
before the heavy integral without a large-N approximation. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian MvPolynomial
open scoped Classical ComplexConjugate
variable {n:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
def matrixEval(A:Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ))(z:ι→ℂ):M n:=
 fun i j=>eval z (A i j)
def polyTrace(A:Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)):MvPolynomial ι ℂ:=∑i,A i i

theorem heavy_norm(A:Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)):
 Integrable (fun z=>normSq (matrixEval A z)) (ensemble ι) ∧
 (∫z,normSq (matrixEval A z) ∂ensemble ι)=∑i,∑j,inner (A i j) (A i j):=by
 unfold normSq matrixEval
 have I(i j:Fin n):=integrable_pair (A i j) (A i j)
 refine ⟨integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j)),?_⟩
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
 simp_rw [integral_finsetSum _ (fun j _=>I _ j)]
 rfl

lemma eval_poly_trace(A:Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ))(z:ι→ℂ):
 tr (matrixEval A z)=eval z (polyTrace A):=by simp [polyTrace,tr,matrixEval]

theorem original_double_integral(A:Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)):
 Integrable (fun z=>∫x,normSq (matrixEval A z*light x-light x*matrixEval A z)
     ∂ensemble (Fin n×Fin n)) (ensemble ι) ∧
 (∫z, (∫x,normSq (matrixEval A z*light x-light x*matrixEval A z)
     ∂ensemble (Fin n×Fin n)) ∂ensemble ι)=
 2*(n:ℂ)*(∑i,∑j,inner (A i j) (A i j))-2*inner (polyTrace A) (polyTrace A):=by
 have E(z:ι→ℂ):
     (∫x,normSq (matrixEval A z*light x-light x*matrixEval A z) ∂ensemble (Fin n×Fin n))=
     2*(n:ℂ)*normSq (matrixEval A z)-2*(conj (eval z (polyTrace A))*eval z (polyTrace A)):=by
   rw [(actual_color_sewing _).2,eval_poly_trace]
   ring
 simp_rw [E]
 have H:Integrable (fun z=>2*(n:ℂ)*normSq (matrixEval A z)) (ensemble ι):=
  (heavy_norm A).1.const_mul _
 have I:= (integrable_pair (polyTrace A) (polyTrace A)).const_mul (2:ℂ)
 refine ⟨H.sub I,?_⟩
 rw [integral_sub H I,integral_const_mul,(heavy_norm A).2]
 rw [integral_const_mul]
 rfl

#print axioms original_double_integral
end AdS5CFT4.Protected.IndependentLight

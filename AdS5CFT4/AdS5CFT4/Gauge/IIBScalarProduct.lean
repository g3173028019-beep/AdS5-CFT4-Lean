import AdS5CFT4.Gauge.IIBProductRicci
/-! Genuine scalar covariant differential operators on the arbitrary
five-dimensional product with a scalar pulled back from the external
factor. All internal/mixed first and second derivatives and
connection terms vanish, and gradient products and covariant
Laplacians are exactly the five-dimensional ones. This is the
analytic prerequisite for the universal axion--dilaton truncation. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Real Matrix Filter
open scoped Topology BigOperators

def gradPart(u:X→ℝ)(x:X)(a:I):ℝ:=deriv (fun t=>u (shift x a t)) 0
def dGrad(u:X→ℝ)(x:X)(a b:I):ℝ:=deriv (fun t=>gradPart u (shift x a t) b) 0
def productGrad(u:X→ℝ)(x:XX)(a:J):ℝ:=deriv (fun t=>u (shiftBoth x a t).1) 0
def productDGrad(u:X→ℝ)(x:XX)(a b:J):ℝ:=deriv (fun t=>productGrad u (shiftBoth x a t) b) 0

def extendGrad(v:I→ℝ):J→ℝ
  | .inl i=>v i
  | .inr _=>0

theorem actual_product_grad(u:X→ℝ)(x:XX)(a:J):
    productGrad u x a=extendGrad (gradPart u x.1) a:=by
  cases a <;>simp [productGrad,extendGrad,shiftBoth,gradPart]

theorem actual_product_dgrad(u:X→ℝ)(x:XX)(a b:J):
    productDGrad u x a b=block (dGrad u x.1) 0 a b:=by
  unfold productDGrad
  simp_rw [actual_product_grad]
  cases a <;>cases b <;>simp [shiftBoth,extendGrad,block,dGrad]

def hess(P:Patch)(u:X→ℝ)(x:X)(i j:I):ℝ:=
  dGrad u x i j-∑k:I,connection P x k i j*gradPart u x k
def productHess(A B:Patch)(u:X→ℝ)(x:XX)(i j:J):ℝ:=
  productDGrad u x i j-∑k:J,productConnection A B x k i j*productGrad u x k

theorem actual_scalar_hessian(A B:Patch)(u:X→ℝ)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)(i j:J):
    productHess A B u x i j=block (hess A u x.1) 0 i j:=by
  unfold productHess
  simp_rw [actual_product_dgrad,actual_product_connection A B x ha hb,actual_product_grad,Fintype.sum_sum_type]
  cases i <;>cases j <;>simp [block,triBlock,extendGrad,hess]

def gradDot(P:Patch)(u v:X→ℝ)(x:X):ℝ:=
  ∑i:I,∑j:I,(P.g x)⁻¹ i j*gradPart u x i*gradPart v x j
def productGradDot(A B:Patch)(u v:X→ℝ)(x:XX):ℝ:=
  ∑i:J,∑j:J,(productMetric A B x)⁻¹ i j*productGrad u x i*productGrad v x j

theorem actual_gradient_dot(A B:Patch)(u v:X→ℝ)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U):
    productGradDot A B u v x=gradDot A u v x.1:=by
  unfold productGradDot gradDot productMetric
  rw [block_inverse (A.nonsingular _ ha) (B.nonsingular _ hb)]
  simp_rw [actual_product_grad,Fintype.sum_sum_type]
  simp [block,extendGrad]

def laplace(P:Patch)(u:X→ℝ)(x:X):ℝ:=
  ∑i:I,∑j:I,(P.g x)⁻¹ i j*hess P u x i j
def productLaplace(A B:Patch)(u:X→ℝ)(x:XX):ℝ:=
  ∑i:J,∑j:J,(productMetric A B x)⁻¹ i j*productHess A B u x i j
theorem actual_scalar_laplacian(A B:Patch)(u:X→ℝ)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U):
    productLaplace A B u x=laplace A u x.1:=by
  unfold productLaplace laplace productMetric
  rw [block_inverse (A.nonsingular _ ha) (B.nonsingular _ hb)]
  simp_rw [actual_scalar_hessian A B u x ha hb,Fintype.sum_sum_type]
  simp [block]

#print axioms actual_product_grad
#print axioms actual_product_dgrad
#print axioms actual_scalar_hessian
#print axioms actual_gradient_dot
#print axioms actual_scalar_laplacian
end AdS5CFT4.Gauge.IIBProduct

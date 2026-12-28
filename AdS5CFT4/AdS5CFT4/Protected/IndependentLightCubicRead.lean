import AdS5CFT4.Protected.IndependentLightSquareSewing
import AdS5CFT4.Protected.IndependentLightHeavyRead
/-! Independent cubic light, with the actual derivative 3X²
and measured square-matrix color covariance. The original
strip Hamiltonian and old heavy Euler/center moments and
raw light norm are the same separate physical inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian MvPolynomial
open scoped Classical ComplexConjugate
variable {n:ℕ}
def cubicVertex(F:P n):ℂ:=
 9*(∫z,(∫x,normSq (squareComm (matrixEval (gradient F) z) x)
   ∂ensemble (Fin n×Fin n)) ∂ensemble (Fin n×Fin n))

theorem actual_cubic_to_quadratic(F:P n):
 cubicVertex F=(9/4:ℂ)*(n:ℂ)*measuredVertex F:=by
 unfold cubicVertex measuredVertex
 have E(z:Fin n×Fin n→ℂ):
   (∫x,normSq (squareComm (matrixEval (gradient F) z) x) ∂ensemble (Fin n×Fin n))=
   (n:ℂ)*(∫x,normSq (matrixEval (gradient F) z*light x-light x*matrixEval (gradient F) z)
     ∂ensemble (Fin n×Fin n)):=by
   rw [(actual_square_sewing _).2,(actual_color_sewing _).2]
 simp_rw [E]
 rw [integral_const_mul]
 ring

theorem rectangular_cubic_rayleigh(F:P n)(K:ℕ)(hn:2≤n)
 (hF:inner F F≠0)
 (hEuler:(∑e:Fin n×Fin n,inner (pderiv e F) (pderiv e F))=((n*K:ℕ):ℂ)*inner F F)
 (hCenter:inner (centerDerivative F) (centerDerivative F)=(K:ℂ)*inner F F):
 cubicVertex F/(3*(n:ℂ)*((n:ℂ)^2+1)*inner F F)=
 6*(K:ℂ)*((n:ℂ)^2-1)/((n:ℂ)^2+1):=by
 rw [actual_cubic_to_quadratic,moment_read F (n*K) K hEuler hCenter,Nat.cast_mul]
 have hn0:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
 have hp:(0:ℝ)<(n:ℝ)^2+1:=by positivity
 have hnp:(n:ℂ)^2+1≠0:=by exact_mod_cast hp.ne'
 field_simp [hn0,hnp,hF]
 ring

#print axioms actual_cubic_to_quadratic
#print axioms rectangular_cubic_rayleigh
end AdS5CFT4.Protected.IndependentLight

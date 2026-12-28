import AdS5CFT4.Protected.IndependentLightHeavySewing
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! The measured independent-light sewing for the actual
matrix-transpose holomorphic gradient. The older positive
D₂ derivative form and the heavy homogeneous/center
moment are explicitly separate inputs for the Rayleigh
readout, not re-proved here. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian MvPolynomial
open scoped Classical ComplexConjugate
variable {n:ℕ}
abbrev P(n:ℕ):=MvPolynomial (Fin n×Fin n) ℂ
def gradient(F:P n):Matrix (Fin n) (Fin n) (P n):=fun i j=>pderiv (j,i) F
def centerDerivative(F:P n):P n:=∑i:Fin n,pderiv (i,i) F
def measuredVertex(F:P n):ℂ:=
 4*(∫z, (∫x,normSq (matrixEval (gradient F) z*light x-light x*matrixEval (gradient F) z)
    ∂ensemble (Fin n×Fin n)) ∂ensemble (Fin n×Fin n))

/-- The factor 4 is the squared derivative of the degree-two light trace. -/
theorem actual_vertex_moment(F:P n):
 measuredVertex F=8*(n:ℂ)*(∑e:Fin n×Fin n,inner (pderiv e F) (pderiv e F))-
 8*inner (centerDerivative F) (centerDerivative F):=by
 unfold measuredVertex
 rw [(original_double_integral (gradient F)).2]
 have T:polyTrace (gradient F)=centerDerivative F:=rfl
 have G:(∑i,∑j,inner ((gradient F) i j) ((gradient F) i j))=
    ∑e:Fin n×Fin n,inner (pderiv e F) (pderiv e F):=by
   rw [Fintype.sum_prod_type]
   simp only [gradient]
   rw [sum_comm]
 rw [T,G];ring

theorem moment_read(F:P n)(J K:ℕ)
 (hEuler:(∑e:Fin n×Fin n,inner (pderiv e F) (pderiv e F))=(J:ℂ)*inner F F)
 (hCenter:inner (centerDerivative F) (centerDerivative F)=(K:ℂ)*inner F F):
 measuredVertex F=8*((n:ℂ)*J-K)*inner F F:=by
 rw [actual_vertex_moment,hEuler,hCenter];ring

/-- Conditional physical read with homogeneous J=NK and center
occupation K. The actual U(N) determinant and center oscillator
identities in the earlier measured Slater/CCR results supply
these moment premises (not an assumed planted eigenvalue). -/
theorem rectangular_rayleigh(F:P n)(K:ℕ)(hn:2≤n)
 (hF:inner F F≠0)
 (hEuler:(∑e:Fin n×Fin n,inner (pderiv e F) (pderiv e F))=((n*K:ℕ):ℂ)*inner F F)
 (hCenter:inner (centerDerivative F) (centerDerivative F)=(K:ℂ)*inner F F):
 measuredVertex F/(2*(n:ℂ)^2*inner F F)=4*(K:ℂ)*(1-1/(n:ℂ)^2) ∧
 measuredVertex F/(2*((n:ℂ)^2-1)*inner F F)=4*(K:ℂ):=by
 rw [moment_read F (n*K) K hEuler hCenter,Nat.cast_mul]
 have hn0:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
 have hp:(0:ℝ)<(n:ℝ)^2-1:=by
   have A:(2:ℝ)≤n:=by exact_mod_cast hn
   nlinarith
 have hnp:(n:ℂ)^2-1≠0:=by exact_mod_cast hp.ne'
 constructor <;> field_simp [hn0,hnp,hF] <;> ring

#print axioms actual_vertex_moment
#print axioms rectangular_rayleigh
end AdS5CFT4.Protected.IndependentLight

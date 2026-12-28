import AdS5CFT4.SUSY.NSBoundaryFields
/-! Actual bosonic variational normal flux from the original
finite-colour trace Lagrangian's first_variation theorem.
For the full reflected regular boundary variations its value
vanishes term by term, even for noncommuting interior fields.
No global Stokes theorem/counterterms are postulated. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open ClassicalSYM AdS5CFT4.Gauge
def traceFlux {N:ℕ}(k:ℂ)(w:Label→ℂ)(C0 a:VecField N)(μ:Space):P4:=
 C (4*k)*∑j:Label,C (w (.inl μ)*w j)*pair (tensor pc C0 (.inl μ) j) (a j)
-- Direct i = physical coordinate μ summand of Gauge.boundary;
-- the whole spacetime Finset wrapper is not needed for normal flux.
theorem actual_flux_derivative {N:ℕ}(k:ℂ)(w:Label→ℂ)(C0 a:VecField N)(μ:Space):
 pderiv μ (traceFlux k w C0 a μ)=
 4*C k*∑j:Label,C (w (.inl μ))*C (w j)*baseD pc (.inl μ) (pair (tensor pc C0 (.inl μ) j) (a j)):=by
 unfold traceFlux
 simp only [pderiv_mul,pderiv_C,zero_mul,zero_add,map_sum,map_mul,map_ofNat]
 have H:pderiv μ (4:P4)=0:=by
  have E:(4:P4)=C (4:ℂ):=(map_ofNat C 4).symm
  rw [E,pderiv_C]
 rw [H]
 simp only [zero_mul,mul_zero,zero_add]
 rfl
lemma eval_trace_pair {N:ℕ}(x:Space→ℂ)(A B:Colour N P4):
 MvPolynomial.eval x (pair A B)=pair (boundaryEval x A) (boundaryEval x B):=by
 simp [pair,boundaryEval,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.map_apply]
theorem actual_zero_boundary_flux {N:ℕ}(x:Space→ℂ)(hx:x 3=0)(k:ℂ)(w:Label→ℂ)
 (C0 a:VecField N)(e:reflectedFields C0)(f:reflectedFields a):
 MvPolynomial.eval x (traceFlux k w C0 a 3)=0:=by
 unfold traceFlux
 simp only [map_mul,map_sum,eval_C,eval_trace_pair]
 suffices H:(∑j:Label,w (.inl 3)*w j*pair (boundaryEval x (tensor pc C0 (.inl 3) j)) (boundaryEval x (a j)))=0 by
  rw [H,mul_zero]
 apply Finset.sum_eq_zero
 intro j _
 rcases sign_alternatives j with hj|hj
 · rw [actual_normal_Neumann x hx C0 e j hj]
   simp [pair]
 · rw [actual_Dirichlet x hx a f j hj]
   simp [pair]
#print axioms actual_flux_derivative
#print axioms actual_zero_boundary_flux
end AdS5CFT4.SUSY.IIBSpin.NSBoundary

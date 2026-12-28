import AdS5CFT4.SUSY.ModularDegenerateSecular
import AdS5CFT4.SUSY.MarginalSpectralJets
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Actual differentiated eigen-equation of a
degenerate closed spectral packet, with no chosen
initial basis vector or assumption of branch isolation.
A differentiable selected branch is an explicit input;
its directional slope is an eigenvalue of the true
first marginal source matrix. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Complex Matrix Filter Finset MarginalSpectral
open scoped Topology
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_degenerate_first (P:SpectralPath I)(E:ℂ)
    (H:∀i j,P.H 0 i j=if i=j then E else 0)(F:P.e 0=E)(i:I):
    ∑j,P.H1 0 i j*P.v 0 j=P.e1 0*P.v 0 i:=by
  have J:=(actual_first_equation P).self_of_nhds i
  unfold firstL firstR at J
  rw [sum_add_distrib] at J
  simp_rw [H,ite_mul,zero_mul,F] at J
  simp at J
  exact J

theorem actual_degenerate_slope_det(P:SpectralPath I)(E:ℂ)
    (H:∀i j,P.H 0 i j=if i=j then E else 0)(F:P.e 0=E)(N:P.v 0≠0)
    (V:Matrix I I ℂ)(R:∀i j,V i j=P.H1 0 i j):
    Matrix.det (P.e1 0 • (1:Matrix I I ℂ)-V)=0:=by
  have J:V*ᵥ(P.v 0)=P.e1 0 • (P.v 0):=by
    funext i
    simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,R]
    exact actual_degenerate_first P E H F i
  have K:(P.e1 0 • (1:Matrix I I ℂ)-V)*ᵥ(P.v 0)=0:=by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,J,sub_self]
  have L:∃i,P.v 0 i≠0:=by
    by_contra h
    push_neg at h
    apply N
    funext i
    exact h i
  obtain ⟨i,hi⟩:=L
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors K (by simpa using hi)

theorem actual_ST_degenerate_slope(P:SpectralPath (Fin 3))(E:ℂ)
    (H:∀i j,P.H 0 i j=if i=j then E else 0)(F:P.e 0=E)(N:P.v 0≠0)
    (V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)
    (A:∀v i j,V v i j=star (V v j i))(v:ℂ)
    (R:∀i j,V v i j=P.H1 0 i j):
    tripletPolynomial (V 1 1 0) (V 1 2 1) (V 1 0 2) v (P.e1 0)=0:=by
  rw [←actual_covariant_triplet_det V W A]
  exact actual_degenerate_slope_det P E H F N (V v) R

#print axioms actual_degenerate_first
#print axioms actual_degenerate_slope_det
#print axioms actual_ST_degenerate_slope
end AdS5CFT4.SUSY.ModularSpectrum

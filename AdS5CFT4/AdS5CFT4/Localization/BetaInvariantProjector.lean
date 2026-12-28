import AdS5CFT4.Localization.BetaInvariantCut
import AdS5CFT4.Localization.BetaMomentMetric
/-! Orthogonal projector form of D-flat complete reducibility.
For any actual Hermitian idempotent P and A, invariance of its
range means (1-P)AP=0. The true D-moment forces the reverse block
to vanish, so all matrices preserve the orthogonal complement.
No F-term or generic rank assumption is needed here. -/
noncomputable section
open Matrix Finset Complex Unitary
open scoped ComplexConjugate ComplexOrder
namespace AdS5CFT4.Localization.BetaMoment

theorem diagonal_cut_of_projector{d m:ℕ}(g:Fin d → ℝ)(A:Fin m → MatC d)
    (G:∀i,g i=0 ∨ g i=1)
    (H:∀r,(1-diagMetric g)*A r*diagMetric g=0):
    ∀r i j,g i=0 → g j=1 → A r i j=0:=by
  intro r i j I J
  have E:=congrArg (fun B:MatC d=>B i j) (H r)
  have T:(1:MatC d)-diagMetric g=diagonal (fun i=>((1-g i:ℝ):ℂ)):=by
    ext i j
    by_cases E:i=j <;> simp [diagMetric,Matrix.one_apply,Matrix.diagonal_apply,E]
  rw [T,diagMetric,Matrix.mul_diagonal,Matrix.diagonal_mul] at E
  simp [I,J] at E
  exact E

theorem actual_projector_reduces{d m:ℕ}(P:MatC d)(H:P.IsHermitian)(E:P*P=P)
    (A:Fin m → MatC d)(D:normalMoment A=0)
    (S:∀r,(1-P)*A r*P=0):∀r,Commute P (A r):=by
  let C:MatC d ≃⋆ₐ[ℂ] MatC d:=conjStarAlgAut ℂ _ (star H.eigenvectorUnitary)
  let g:Fin d → ℝ:=H.eigenvalues
  have CP:C P=diagMetric g:=H.conjStarAlgAut_star_eigenvectorUnitary
  have Q:diagMetric g*diagMetric g=diagMetric g:=by rw [←CP,←map_mul,E]
  have G(i:Fin d):g i=0 ∨ g i=1:=by
    have T:=congrArg (fun B:MatC d=>B i i) Q
    simp [diagMetric,Matrix.diagonal_mul_diagonal] at T
    have R:(g i)*(g i-1)=0:=by
      have J:=congrArg Complex.re T
      simp [Complex.mul_re] at J
      nlinarith
    rcases mul_eq_zero.mp R with R|R
    · exact Or.inl R
    · exact Or.inr (sub_eq_zero.mp R)
  have D':normalMoment (fun r=>C (A r))=0:=by rw [←conj_normal C A,D,map_zero]
  have S'(r:Fin m):(1-diagMetric g)*C (A r)*diagMetric g=0:=by
    rw [←CP,←map_one C,←map_sub,←map_mul,←map_mul,S,map_zero]
  have M:=cut_invariance_iff (fun r=>C (A r)) g G D' (diagonal_cut_of_projector g _ G S')
  intro r
  change P*A r=A r*P
  apply C.injective
  simp only [map_mul]
  change C P*C (A r)=C (A r)*C P
  rw [CP]
  exact (M r).eq

theorem actual_complement_reduces{d m:ℕ}(P:MatC d)(H:P.IsHermitian)(E:P*P=P)
    (A:Fin m → MatC d)(D:normalMoment A=0)
    (S:∀r,(1-P)*A r*P=0):∀r,P*A r*(1-P)=0:=by
  intro r
  have C: P*A r=A r*P:=(actual_projector_reduces P H E A D S r).eq
  rw [C,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,E,sub_self,Matrix.mul_zero]

#print axioms actual_projector_reduces
#print axioms actual_complement_reduces
end AdS5CFT4.Localization.BetaMoment

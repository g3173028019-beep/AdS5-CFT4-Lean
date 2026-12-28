import AdS5CFT4.Perturbative.BCJFourJacobi
import Mathlib.Tactic.FieldSimp
/-! # Ward replacement on the actual full four-gluon tree.
The longitudinal replacement e₁→k₁ shifts each contact-completed
numerator by the same multiple of its propagator. Thus color Jacobi
cancels the Ward variation, as does kinematic Jacobi in the second
copy. This is a component calculation, not an assumed on-shell Ward identity. -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace AdS5CFT4.Perturbative.BCJFour
def longitudinal (A : State) : State := { A with e := A.p, ep := A.np }

def wardCoeff (A : State) : ℂ :=
  dot A.f A.g*(dot A.h A.p+2*dot A.h A.q)-
  dot A.f A.h*(dot A.g A.p+2*dot A.g A.q)+
  dot A.g A.h*(dot A.f A.p+2*dot A.f A.r)

theorem actual_Ward_numerators (A : State) :
    nS (longitudinal A)=S A*wardCoeff A ∧
    nT (longitudinal A)=T A*wardCoeff A ∧
    nU (longitudinal A)=U A*wardCoeff A := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [nS,nT,nU,rawS,rawT,rawU,qS,qT,qU,
      S,T,U,wardCoeff,contact,cubic_expand,longitudinal] <;>
    simp only [A.conserve,dot_add,dot_add_right,dot_neg,dot_neg_right] <;>
    simp only [A.np,A.nq,A.nr,
      dot_comm A.g A.f,dot_comm A.h A.f,dot_comm A.h A.g,
      dot_comm A.p A.f,dot_comm A.p A.g,dot_comm A.p A.h,
      dot_comm A.q A.f,dot_comm A.q A.g,dot_comm A.q A.h,
      dot_comm A.q A.p,dot_comm A.r A.f,dot_comm A.r A.g,
      dot_comm A.r A.h,dot_comm A.r A.p,dot_comm A.r A.q,
      A.fq,A.gr,null_gram A,last_transverse A] <;> ring

def amplitude {N : ℕ} (A : State) (a b c d : M N) : ℂ :=
  color a b c d*nS A/S A+color b c a d*nT A/T A+color c a b d*nU A/U A

/-- The contact-completed numerators reproduce the Feynman sum,
including the genuine quartic tensor. -/
theorem actual_Feynman_amplitude {N : ℕ} (A : State) (a b c d : M N)
    (hs : S A≠0) (ht : T A≠0) (hu : U A≠0) :
    amplitude A a b c d=
    color a b c d*(rawS A/S A+qS A)+
    color b c a d*(rawT A/T A+qT A)+
    color c a b d*(rawU A/U A+qU A) := by
  unfold amplitude nS nT nU
  field_simp [hs,ht,hu] <;>ring

theorem actual_longitudinal_amplitude {N : ℕ} (A : State) (a b c d : M N)
    (hs : S A≠0) (ht : T A≠0) (hu : U A≠0) :
    amplitude (longitudinal A) a b c d=0 := by
  rcases actual_Ward_numerators A with ⟨H1,H2,H3⟩
  unfold amplitude
  rw [H1,H2,H3]
  change color a b c d*(S A*wardCoeff A)/S A+
    color b c a d*(T A*wardCoeff A)/T A+
    color c a b d*(U A*wardCoeff A)/U A=0
  field_simp [hs,ht,hu]
  linear_combination (wardCoeff A)*color_Jacobi a b c d

end AdS5CFT4.Perturbative.BCJFour
#print axioms AdS5CFT4.Perturbative.BCJFour.actual_Ward_numerators
#print axioms AdS5CFT4.Perturbative.BCJFour.actual_longitudinal_amplitude

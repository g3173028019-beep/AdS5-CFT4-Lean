import AdS5CFT4.SUSY.CoulombSixShift
/-! arXiv:1505.07093 Eq.2.15–2.16. Actual spinor-index sewing
of two same-chirality legs, with the Feynman-'t Hooft gauge
field-strength propagator as physical input. Verify in the
two-component spin frame, rather than assuming a scalar 2i
contraction. The momentum determinant identity is independent. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombSix
open Finset
open scoped BigOperators
def eps (a b:Fin 2):ℂ:=if a=0 then (if b=1 then 1 else 0) else if b=0 then -1 else 0
def symPair (a b c d:Fin 2):ℂ:=(eps a c*eps b d+eps a d*eps b c)/2
def rankOne (w:Weyl) (a b:Fin 2):ℂ:=w a*w b
def omegaLeg (w:Weyl)(a b:Fin 2):ℂ:=∑c:Fin 2,∑d:Fin 2,rankOne w c d*symPair c d a b
def omegaRead (w z:Weyl):ℂ:=∑a:Fin 2,∑b:Fin 2,rankOne z a b*omegaLeg w a b

theorem omega_spinor (w z:Weyl):omegaRead w z=(w 0*z 1-w 1*z 0)^2 :=by
  simp [omegaRead,omegaLeg,rankOne,symPair,eps,Fin.sum_univ_two]
  ring

def propagator (a b c d:Fin 2):ℂ:=Complex.I*(eps a c*eps b d+eps a d*eps b c)
def sew (w z:Weyl):ℂ:=∑a:Fin 2,∑b:Fin 2,∑c:Fin 2,∑d:Fin 2,
    omegaLeg w a b *propagator a b c d*omegaLeg z c d

theorem actual_sewing (w z:Weyl):sew w z=2*Complex.I*omegaRead w z :=by
  rw [omega_spinor]
  simp [sew,omegaLeg,rankOne,symPair,propagator,eps,Fin.sum_univ_two]
  ring

def pAlternating (p:Fin 2→Fin 2→ℂ)(a b:Fin 2):ℂ:=
    ∑c:Fin 2,∑d:Fin 2,p a c*eps c d*p b d
theorem p_epsilon (p:Fin 2→Fin 2→ℂ)(a b:Fin 2):
    pAlternating p a b=(p 0 0*p 1 1-p 0 1*p 1 0)*eps a b := by
  fin_cases a <;> fin_cases b <;>simp [pAlternating,Fin.sum_univ_two,eps] <;>ring

#print axioms omega_spinor
#print axioms actual_sewing
#print axioms p_epsilon
end AdS5CFT4.SUSY.Ward.CoulombSix

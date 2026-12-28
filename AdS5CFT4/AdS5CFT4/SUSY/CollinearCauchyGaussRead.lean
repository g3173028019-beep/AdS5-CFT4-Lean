import AdS5CFT4.SUSY.CollinearCauchyLegendreMoment
import AdS5CFT4.SUSY.LightconeRealSeedRatio
/-! Actual collinear Gauss relation of all integer exchanged half-weights
to shifted Legendre Cauchy moments. Match the factorial coefficients
via their literal Gauss recurrence, not via formal Q-function notation. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Polynomial MeasureTheory RChannel MarginalSpin PositiveLightcone

def cauchyMass(n:ℕ):ℝ:=(n.factorial:ℝ)^2/((n+n+1).factorial:ℝ)
def momentAtom(n k:ℕ):ℝ:=((n+k).factorial:ℝ)^2/((k.factorial:ℝ)*((n+n+k+1).factorial:ℝ))

lemma actual_cauchyMass_pos(n:ℕ):0<cauchyMass n:=by unfold cauchyMass;positivity

theorem actual_momentAtom_gauss(n k:ℕ):
    momentAtom n k=cauchyMass n*MarginalSpin.coeff ((n:ℝ)+1) 0 k:=by
  induction k with
  | zero=>simp [momentAtom,cauchyMass,MarginalSpin.coeff_zero]
  | succ k ih=>
    rw [MarginalSpin.coeff_step (by positivity) 0 k]
    rw [mul_left_comm (cauchyMass n),←ih]
    unfold momentAtom
    rw [show n+(k+1)=n+k+1 by omega,show n+n+(k+1)+1=n+n+k+1+1 by omega,
      Nat.factorial_succ (n+k),Nat.factorial_succ k,Nat.factorial_succ (n+n+k+1)]
    push_cast
    have P:(k.factorial:ℝ)≠0:=by positivity
    have Q:((n+n+k+1).factorial:ℝ)≠0:=by positivity
    have R:(k:ℝ)+1≠0:=by positivity
    have T:((n:ℝ)+n+k+1+1)≠0:=by positivity
    have U:2*((n:ℝ)+1)+k≠0:=by positivity
    field_simp [P,Q,R,T,U] <;> ring

theorem actual_legendre_monomial_gauss(n k:ℕ):
    (∫t in (0:ℝ)..1,(realLeg n).eval t*t^(n+k))=
      (-1:ℝ)^n*cauchyMass n*MarginalSpin.coeff ((n:ℝ)+1) 0 k:=by
  rw [actual_legendre_monomial_above]
  calc
    _=(-1:ℝ)^n*momentAtom n k:=by unfold momentAtom;ring
    _=_:=by rw [actual_momentAtom_gauss];ring

#print axioms actual_momentAtom_gauss
#print axioms actual_legendre_monomial_gauss
end AdS5CFT4.SUSY.CollinearCauchy

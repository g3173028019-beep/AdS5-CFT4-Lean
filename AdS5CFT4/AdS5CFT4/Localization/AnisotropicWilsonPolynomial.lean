import AdS5CFT4.Localization.Center
import AdS5CFT4.Localization.MagneticPositivity
/-! # Actual finite-rank anisotropic electric Wilson source polynomial
For arbitrary fixed real color source h, remove exactly exp(t²|h|²/2)
from the actual tilted Vandermonde² Gaussian integral. The remaining
function is a positive real polynomial, by the true Gaussian Stein
recurrence and the unrestricted determinant expansion. -/
open Real Finset Polynomial
noncomputable section
namespace AdS5CFT4.Localization.AnisotropicWilson

def tiltedPoly : ℕ→ℝ[X]
  | 0=>1
  | 1=>X
  | n+2=>X*tiltedPoly (n+1)+C (n+1:ℝ)*tiltedPoly n

theorem actual_moment(n:ℕ)(t:ℝ):tiltedMoment n t=exp (t^2/2)*(tiltedPoly n).eval t:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [tiltedPoly]
  | one=>rw [tiltedMoment_one,tiltedMoment_zero,tiltedPoly];simp;ring
  | more n A B=>
    rw [tiltedMoment_recurrence,A,B,tiltedPoly]
    simp [eval_add,eval_mul]
    push_cast
    ring

def lengthSq{N:ℕ}(h:cartan N):ℝ:=∑ i,(h i)^2
def scaled{N:ℕ}(h:cartan N)(t:ℝ):cartan N:=fun i↦t*h i
def sourcePoly{N:ℕ}(h:cartan N):ℝ[X]:=
  ∑ p:Equiv.Perm (Fin N),∑ q:Equiv.Perm (Fin N),
    C (eps p*eps q)*∏ i:Fin N,(tiltedPoly ((p i).val+(q i).val)).comp (C (h i)*X)

theorem source_poly_exact{N:ℕ}(h:cartan N)(t:ℝ):
    sourceIntegral (scaled h t)=exp (t^2*lengthSq h/2)*(sourcePoly h).eval t:=by
  rw [sourceIntegral_permutation_formula]
  unfold sourcePoly
  simp only [eval_finsetSum,eval_mul,eval_C,eval_prod,eval_comp,eval_X,scaled,actual_moment,prod_mul_distrib]
  have A:(∏i:Fin N,exp ((t*h i)^2/2))=exp (t^2*lengthSq h/2):=by
    rw [←exp_sum];congr 1
    unfold lengthSq
    simp_rw [mul_pow]
    rw [←Finset.sum_div,←mul_sum]
  -- The source polynomial evaluates at h_i t, while the tilt uses t h_i.
  simp_rw [show ∀i:Fin N,h i*t=t*h i by intro i;ring,A,Finset.mul_sum]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  ring

theorem poly_positive{N:ℕ}(h:cartan N)(t:ℝ):0<(sourcePoly h).eval t:=by
  have P:=MagneticPositivity.electric_positive (scaled h t)
  rw [source_poly_exact] at P
  exact pos_of_mul_pos_right P (exp_pos _).le

theorem poly_ne_zero{N:ℕ}(h:cartan N):sourcePoly h≠0:=by
  intro A
  have P:=poly_positive h 0
  rw [A,eval_zero] at P
  exact lt_irrefl _ P

#print axioms source_poly_exact
#print axioms poly_positive
end AdS5CFT4.Localization.AnisotropicWilson

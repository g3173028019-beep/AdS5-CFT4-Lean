import AdS5CFT4.Localization.SelectedMagneticPhase
/-! Two different finite Gaussian oscillator occupations at the
opposite poles of a magnetic circle. The true displaced integral
is covariant, rather than invariant, under the conjugate phase
rotation. The covariance power is the difference of total degree.
This is the mathematical core of the charge-J pole insertion. -/
open Finset MeasureTheory Matrix
open scoped BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open SelectedMagnetic MagneticHermite MagneticOscillator

def mixed{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w:ℂ):ℂ:=
  ∫x,A ν B z x*A μ B w x ∂gaussianCartan N
def sector{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w:ℂ)
    (p q:Equiv.Perm (Fin N))(x:cartan N):ℂ:=
  eps p*eps q*∏i,pair (ν (p i)) (μ (q i)) (z*(B i:ℂ)) (w*(B i:ℂ)) (x i)
lemma expansion_pair{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w:ℂ)(x:cartan N):
    A ν B z x*A μ B w x=
      ∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),sector ν μ B z w p q x:=by
  rw [SelectedMagnetic.expansion,SelectedMagnetic.expansion,sum_mul]
  apply sum_congr rfl;intro p _;rw [mul_sum]
  apply sum_congr rfl;intro q _
  simp [sector,pair,SelectedMagnetic.eps,prod_mul_distrib];ring
lemma sector_integrable{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w:ℂ)(p q:Equiv.Perm (Fin N)):
    Integrable (sector ν μ B z w p q) (gaussianCartan N):=
  (Integrable.fintype_prod (f:=fun i:Fin N↦pair (ν (p i)) (μ (q i)) (z*(B i:ℂ)) (w*(B i:ℂ)))
    (fun _↦pair_i ..)).const_mul _
theorem mixed_integrable{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w:ℂ):
    Integrable (fun x↦A ν B z x*A μ B w x) (gaussianCartan N):=by
  simp_rw [expansion_pair]
  exact integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_integrable _ _ _ _ _ p q))
theorem contractions{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w:ℂ):
    mixed ν μ B z w=∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),eps p*eps q*
      ∏i,gram (ν (p i)) (μ (q i)) (z*(B i:ℂ)) (w*(B i:ℂ)):=by
  unfold mixed
  simp_rw [expansion_pair]
  rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_integrable _ _ _ _ _ p q))]
  simp_rw [integral_finsetSum _ (fun q _↦sector_integrable _ _ _ _ _ _ q),sector,integral_const_mul]
  apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
  apply congrArg (fun a:ℂ↦(eps p*eps q)*a)
  exact integral_fin_nat_prod_eq_prod (μ:=fun _:Fin N↦stdGaussian) _
theorem phase_covariant{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w s t:ℂ)(ST:s*t=1):
    mixed ν μ B (s*z) (t*w)=s^(∑i,ν i)*t^(∑i,μ i)*mixed ν μ B z w:=by
  rw [contractions,contractions,mul_sum]
  apply sum_congr rfl;intro p _
  rw [mul_sum]
  apply sum_congr rfl;intro q _
  simp_rw [mul_assoc s z,mul_assoc t w,phase ST,prod_mul_distrib]
  have P:(∏i,s^(ν (p i)))=s^(∑i,ν i):=by rw [prod_pow_eq_pow_sum,Equiv.sum_comp p ν]
  have T:(∏i,t^(μ (q i)))=t^(∑i,μ i):=by rw [prod_pow_eq_pow_sum,Equiv.sum_comp q μ]
  rw [P,T]
  ring
theorem grade_phase{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z w s t:ℂ)(ST:s*t=1)
    (J:ℕ)(G:(∑i,ν i)=(∑i,μ i)+J):
    mixed ν μ B (s*z) (t*w)=s^J*mixed ν μ B z w:=by
  rw [phase_covariant _ _ _ _ _ _ _ ST,G,pow_add]
  calc
    _=(s^(∑i,μ i)*t^(∑i,μ i))*(s^J*mixed ν μ B z w):=by ring
    _=_:=by rw [←mul_pow,ST,one_pow,one_mul]
#print axioms mixed_integrable
#print axioms grade_phase
end AdS5CFT4.Localization.MagneticChiral

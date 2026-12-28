import AdS5CFT4.Localization.WilsonResponseStieltjes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Genuine positive Laplace representation of the finite-rank response.
The total positive mass is the actual number of simple roots, N−1;
the linear center-subtracted coefficient has already been matched to the
physical localized Wilson. This is a statement about the real-coupling
protected response, not a Lorentzian spectral density. -/
noncomputable section
open Real Finset Set MeasureTheory
namespace AdS5CFT4.Localization.WilsonZeros

def laplaceDensity(n:ℕ)(t:ℝ):ℝ:=∑r∈rootSet n,sPole n r*exp (-sPole n r*t)

lemma density_nonneg(n:ℕ)(t:ℝ):0≤laplaceDensity n t:=by
  apply sum_nonneg
  intro r R
  exact mul_nonneg (sPole_pos n R).le (exp_pos _).le

lemma density_int(n:ℕ)(x:ℝ)(X:0≤x):
    IntegrableOn (fun t:ℝ=>laplaceDensity n t*exp (-x*t)) (Ioi 0):=by
  simp only [laplaceDensity,sum_mul]
  apply integrable_finsetSum
  intro r R
  have S:=sPole_pos n R
  have H: (fun t:ℝ=>sPole n r*exp (-sPole n r*t)*exp (-x*t))=
      (fun t:ℝ=>sPole n r*exp (-(sPole n r+x)*t)):=by
    funext t
    rw [mul_assoc,←exp_add]
    congr 2
    ring
  rw [H]
  exact (integrableOn_exp_mul_Ioi (by linarith:(-(sPole n r+x):ℝ)<0) 0).const_mul _

theorem density_laplace(n:ℕ){x:ℝ}(X:0≤x):
    (∫ t:ℝ in Ioi 0,laplaceDensity n t*exp (-x*t))=∑r∈rootSet n,sPole n r/(x+sPole n r):=by
  simp only [laplaceDensity,sum_mul]
  have H(r:ℂ): (fun t:ℝ=>sPole n r*exp (-sPole n r*t)*exp (-x*t))=
      (fun t:ℝ=>sPole n r*exp (-(sPole n r+x)*t)):=by
    funext t
    rw [mul_assoc,←exp_add]
    congr 2
    ring
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro r R
    have S:=sPole_pos n R
    rw [H,integral_const_mul,integral_exp_mul_Ioi (by linarith:-(sPole n r+x)<0)]
    simp only [mul_zero,exp_zero,neg_div_neg_eq]
    field_simp [show -(sPole n r+x)≠0 by linarith,show x+sPole n r≠0 by linarith]
    <;> ring
  · intro r R
    rw [H]
    have S:=sPole_pos n R
    exact (integrableOn_exp_mul_Ioi (by linarith:-(sPole n r+x)<0) 0).const_mul _

theorem density_mass(n:ℕ):(∫ t:ℝ in Ioi 0,laplaceDensity n t)=(n:ℝ):=by
  have H:=density_laplace n (le_refl (0:ℝ))
  simp only [neg_zero,zero_mul,exp_zero,mul_one,zero_add] at H
  rw [H]
  have S:∑r∈rootSet n,sPole n r/sPole n r=∑_r∈rootSet n,(1:ℝ):=by
    apply sum_congr rfl
    intro r R
    exact div_self (sPole_pos n R).ne'
  rw [S,sum_const,nsmul_eq_mul,mul_one,rootSet_card]

theorem remainder_measure(n:ℕ){x:ℝ}(X:0≤x):
    remainder n x=∫ t:ℝ in Ioi 0,laplaceDensity n t*(1-exp (-x*t)):=by
  have A:IntegrableOn (laplaceDensity n) (Ioi 0):=by
    simpa only [neg_zero,zero_mul,exp_zero,mul_one] using density_int n 0 (le_refl 0)
  simp_rw [mul_sub,mul_one]
  rw [integral_sub A (density_int n x X),density_mass,density_laplace n X]
  unfold remainder
  have T: (n:ℝ)=∑_r∈rootSet n,(1:ℝ):=by simp [rootSet_card]
  rw [T,←sum_sub_distrib]
  apply sum_congr rfl
  intro r R
  field_simp [(add_pos_of_nonneg_of_pos X (sPole_pos n R)).ne']
  <;> ring

#print axioms density_mass
#print axioms remainder_measure
end AdS5CFT4.Localization.WilsonZeros

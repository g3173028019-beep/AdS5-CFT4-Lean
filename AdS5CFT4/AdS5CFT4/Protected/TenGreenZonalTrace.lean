import AdS5CFT4.Protected.TenGreenZonalOrthogonality
import AdS5CFT4.Protected.TenGreenWeightedSeries
import Mathlib.Data.Nat.Choose.Sum

/-! An independent diagonal trace check on the resolved angular
identity operator: the true harmonic multiplicity of each layer
is recovered by its measured diagonal zonal kernel, not by
counting a fitted angular polynomial. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Zonal
open KK.Polarization RoundFive RoundFive.GeneralMoment MixedExchange MvPolynomial Finset
open AdS5CFT4.Moduli.Multipoles
open MeasureTheory Set
open scoped BigOperators
lemma convolution_count (n:ℕ):
    (∑ij∈antidiagonal n,(ij.1+1)*(ij.2+1))=(n+3).choose 3:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Nat.sum_antidiagonal_succ]
    have E:(∑ij∈antidiagonal n,(ij.1+1+1)*(ij.2+1))=
      (∑ij∈antidiagonal n,(ij.1+1)*(ij.2+1))+(∑ij∈antidiagonal n,(ij.2+1)):=by
      calc
        _=∑ij∈antidiagonal n,((ij.1+1)*(ij.2+1)+(ij.2+1)):=by apply sum_congr rfl;intro ij _;ring
        _=_:=sum_add_distrib
    rw [E,ih]
    have H:=sum_antidiagonal_choose_add 1 n
    simp only [Nat.choose_one_right] at H
    have J:(∑ij∈antidiagonal n,(ij.2+1))=(n+2).choose 2:=by
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H
    rw [J]
    have P:(n+4).choose 3=(n+3).choose 2+(n+3).choose 3:=Nat.choose_succ_succ (n+3) 2
    have Q:(n+3).choose 2=(n+2)+(n+2).choose 2:=by simpa using Nat.choose_succ_succ (n+2) 1
    rw [show n+1+3=n+4 by omega,P,Q]
    omega
lemma gegen_diagonal(n:ℕ):gegen n (1:ℂ) 1=((n+3).choose 3:ℂ):=by
  rw [roots_G n 1 1 1 1 (by norm_num) (by norm_num)]
  simp only [one_pow,mul_one]
  exact_mod_cast convolution_count n
lemma dot_self (s:S):scalar (real6 s) (real6 s)=1:=by
  have H:=S5Spectral.true_radius_eval s
  simpa [radiusSq,scalar,pow_two] using H
theorem actual_diagonal (s:S)(n:ℕ):
    projector s s n=((n:ℂ)+1)*((n:ℂ)+2)^2*((n:ℂ)+3)/(12*(Real.pi:ℂ)^3):=by
  rw [projector,value_is_gegen,dot_self,gegen_diagonal]
  have H:=AdS5CFT4.Protected.TenGreen.choose3 n
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have E:((n+3).choose 3:ℂ)=((n:ℂ)+1)*((n:ℂ)+2)*((n:ℂ)+3)/6:=by linear_combination H/6
  rw [E]
  field_simp [P]
  ring
theorem matches_harmonic_rank (s:S)(k:ℕ):
    projector s s (k+2)=(Module.finrank ℂ (S5Spectral.Harmonic k):ℂ)/(Real.pi:ℂ)^3:=by
  rw [actual_diagonal]
  push_cast
  have H:12*(Module.finrank ℂ (S5Spectral.Harmonic k):ℂ)=((k:ℂ)+3)*(k+4)^2*(k+5):=by
    exact_mod_cast S5Spectral.true_harmonic_multiplicity k
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [P]
  linear_combination -H
#print axioms actual_diagonal
#print axioms matches_harmonic_rank
end AdS5CFT4.Protected.TenGreen.Zonal

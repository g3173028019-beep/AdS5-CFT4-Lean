import AdS5CFT4.Perturbative.FluxTubeCollisionBinomial

/-! Identify the actual absolutely integrated complex Euler wave
with Mathlib's ordinary hypergeometric function on the physical
interior disk. True Gamma recurrence converts measured Euler
moments to the genuine Pochhammer coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real Filter
open AdS5CFT4.SUSY.BetaContour
open Polynomial

theorem choose_poch(a:ℂ)(n:ℕ):chooseA a n=((n.factorial:ℂ))⁻¹*(ascPochhammer ℂ n).eval a:=by
  have H:=Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Ring.multichoose_eq,Polynomial.ascPochhammer_smeval_eq_eval,←Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul] at H
  change (n.factorial:ℂ)*chooseA a n=(ascPochhammer ℂ n).eval a at H
  have N:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  rw [←H,←mul_assoc,inv_mul_cancel₀ N,one_mul]

theorem poch_gamma {z:ℂ}(Z:0<z.re)(n:ℕ):
    Complex.Gamma (z+n)=Complex.Gamma z*(ascPochhammer ℂ n).eval z:=by
  induction n with
  | zero => simp
  | succ n ih =>
    have E:0<(z+n).re:=by simp;positivity
    have N:z+n≠0:=by simpa using no_pole E 0
    rw [show z+((n+1:ℕ):ℂ)=z+n+1 by push_cast;ring,Complex.Gamma_add_one _ N,ih,
      ascPochhammer_succ_right,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_natCast]
    ring

theorem poch_nonzero {z:ℂ}(Z:0<z.re)(n:ℕ):(ascPochhammer ℂ n).eval z≠0:=by
  intro H
  obtain ⟨k,_,E⟩:=(ascPochhammer_eval_eq_zero_iff n z).mp H
  exact no_pole Z k (by linear_combination E)

theorem actual_coeff {a b:ℂ}(A:0<a.re)(B:0<b.re)(n:ℕ):
    prefactor a b*chooseA a n*ratio (b+n) a=
      ordinaryHypergeometricCoefficient a b (a+b) n:=by
  have AB:0<(a+b).re:=by simpa using add_pos A B
  unfold prefactor ratio ordinaryHypergeometricCoefficient
  rw [show b+(n:ℂ)+a=a+b+n by ring,poch_gamma B,poch_gamma AB,choose_poch]
  field_simp [Complex.Gamma_ne_zero_of_re_pos A,Complex.Gamma_ne_zero_of_re_pos B,
    Complex.Gamma_ne_zero_of_re_pos AB,poch_nonzero AB n]
  <;>ring

theorem actual_hypergeom {a b:ℂ}(A:0<a.re)(B:0<b.re){L₀:ℝ}(H:0≤L₀):
    gauss a b L₀=₂F₁ a b (a+b) (arg L₀:ℂ):=by
  have T:=(actual_core_series A B H).mul_left (prefactor a b)
  rw [←actual_euler_integral] at T
  change HasSum (fun n:ℕ=>prefactor a b*(chooseA a n*(arg L₀:ℂ)^n*ratio (b+n) a))
    (gauss a b L₀) at T
  have S:HasSum (fun n:ℕ=>ordinaryHypergeometricCoefficient a b (a+b) n*(arg L₀:ℂ)^n)
      (gauss a b L₀):=by
    apply T.congr_fun
    intro n;rw [←actual_coeff A B];ring
  unfold ordinaryHypergeometric
  rw [ordinaryHypergeometric_sum_eq]
  simpa only [ordinaryHypergeometricCoefficient,smul_eq_mul] using S.tsum_eq.symm

#print axioms actual_hypergeom
end AdS5CFT4.Perturbative.FluxTube.Collision

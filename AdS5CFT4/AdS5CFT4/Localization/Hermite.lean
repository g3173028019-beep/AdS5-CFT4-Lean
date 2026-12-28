import AdS5CFT4.Localization.Eigenvalue
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-! # Tilted Gaussian Stein identity and the actual Hermite Gram matrix
The functional below is an integral, not a formal Wick prescription. -/
open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization

theorem tiltedMoment_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (tiltedMoment n) (tiltedMoment (n+1) t) t :=
  hasDerivAt_integral_pow_mul_exp_real (X := fun x : ℝ ↦ x) (by simp) n

@[simp] theorem tiltedMoment_zero (t : ℝ) :
    tiltedMoment 0 t = Real.exp (t^2/2) := by simpa using tiltedMoment_eq_deriv 0 t

theorem tiltedMoment_one (t : ℝ) : tiltedMoment 1 t = t * tiltedMoment 0 t := by
  have h := tiltedMoment_hasDerivAt 0 t
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (x^2/2)) (t * Real.exp (t^2/2)) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1; simp; ring
  rw [show tiltedMoment 0 = fun x ↦ Real.exp (x^2/2) from funext tiltedMoment_zero] at h
  simpa [mul_comm] using h.unique he

theorem tiltedMoment_recurrence (n : ℕ) (t : ℝ) :
    tiltedMoment (n+2) t = t * tiltedMoment (n+1) t + (n+1 : ℕ) * tiltedMoment n t := by
  induction n generalizing t with
  | zero =>
    have hm := tiltedMoment_hasDerivAt 1 t
    have h := (hasDerivAt_id' t).mul (tiltedMoment_hasDerivAt 0 t)
    rw [show tiltedMoment 1 = fun u ↦ u * tiltedMoment 0 u from funext tiltedMoment_one] at hm
    convert hm.unique h using 1; simp; ring
  | succ n ih =>
    have hm := tiltedMoment_hasDerivAt (n+2) t
    have h := ((hasDerivAt_id' t).mul (tiltedMoment_hasDerivAt (n+1) t)).add
      ((tiltedMoment_hasDerivAt n t).const_mul ((n+1 : ℕ) : ℝ))
    rw [show tiltedMoment (n+2) = fun u ↦ u * tiltedMoment (n+1) u +
      (n+1 : ℕ) * tiltedMoment n u from funext ih] at hm
    convert hm.unique h using 1; simp; ring

/-- Weighted expectation of an honest polynomial under the unit real Gaussian. -/
def gaussianPoly (p : ℝ[X]) (t : ℝ) : ℝ := ∫ x, p.eval x * Real.exp (t*x) ∂stdGaussian

theorem integrable_gaussianPoly (p : ℝ[X]) (t : ℝ) :
    Integrable (fun x ↦ p.eval x * Real.exp (t*x)) stdGaussian := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    exact (ip.add iq).congr (Filter.Eventually.of_forall (fun x ↦ by simp [add_mul]))
  | monomial n a =>
    simpa only [eval_monomial, mul_assoc] using (integrable_tiltedMoment n t).const_mul a

theorem gaussianPoly_add (p q : ℝ[X]) (t : ℝ) :
    gaussianPoly (p+q) t = gaussianPoly p t + gaussianPoly q t := by
  simp only [gaussianPoly, eval_add, add_mul]
  exact integral_add (integrable_gaussianPoly p t) (integrable_gaussianPoly q t)

theorem gaussianPoly_sub (p q : ℝ[X]) (t : ℝ) :
    gaussianPoly (p-q) t = gaussianPoly p t - gaussianPoly q t := by
  simp only [gaussianPoly, eval_sub, sub_mul]
  exact integral_sub (integrable_gaussianPoly p t) (integrable_gaussianPoly q t)

theorem gaussianPoly_C_mul (c : ℝ) (p : ℝ[X]) (t : ℝ) :
    gaussianPoly (C c * p) t = c * gaussianPoly p t := by
  simp [gaussianPoly, mul_assoc, integral_const_mul]

theorem gaussianPoly_monomial (n : ℕ) (c t : ℝ) :
    gaussianPoly (monomial n c) t = c * tiltedMoment n t := by
  simp [gaussianPoly, tiltedMoment, mul_assoc, integral_const_mul]

/-- Gaussian integration by parts, including the tilted source term. -/
theorem gaussianPoly_stein (p : ℝ[X]) (t : ℝ) :
    gaussianPoly (X*p) t = t * gaussianPoly p t + gaussianPoly p.derivative t := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    rw [mul_add, derivative_add, gaussianPoly_add, gaussianPoly_add, gaussianPoly_add, ip, iq]
    ring
  | monomial n c =>
    have hx : X * monomial n c = monomial (n+1) c := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ]
      ring
    rw [hx, derivative_monomial, gaussianPoly_monomial, gaussianPoly_monomial, gaussianPoly_monomial]
    cases n with
    | zero => rw [tiltedMoment_one]; simp; ring
    | succ n => rw [tiltedMoment_recurrence]; simp; ring

/-- Monic probabilists' Hermite polynomial over the reals. -/
def hermiteR (n : ℕ) : ℝ[X] := (Polynomial.hermite n).map (Int.castRingHom ℝ)

@[simp] theorem hermiteR_zero : hermiteR 0 = 1 := by simp [hermiteR]

theorem hermiteR_raise (n : ℕ) :
    hermiteR (n+1) = X * hermiteR n - (hermiteR n).derivative := by
  simp [hermiteR, Polynomial.derivative_map]

theorem hermiteR_lower (n : ℕ) :
    (hermiteR (n+1)).derivative = C ((n+1 : ℕ) : ℝ) * hermiteR n := by
  rw [hermiteR, Polynomial.derivative_map, Polynomial.derivative_hermite_add_one]
  simp [hermiteR]

theorem hermiteR_monic (n : ℕ) : (hermiteR n).Monic :=
  (Polynomial.hermite_monic n).map _

theorem hermiteR_natDegree (n : ℕ) : (hermiteR n).natDegree = n := by
  rw [hermiteR, (Polynomial.hermite_monic n).natDegree_map, Polynomial.natDegree_hermite]

/-- The actual two-orbital tilted Gram integral. -/
def hermiteGram (n m : ℕ) (t : ℝ) : ℝ := gaussianPoly (hermiteR n * hermiteR m) t

theorem hermiteGram_comm (n m : ℕ) (t : ℝ) :
    hermiteGram n m t = hermiteGram m n t := by simp only [hermiteGram, mul_comm]

theorem hermiteRaise_pair (n : ℕ) (q : ℝ[X]) (t : ℝ) :
    gaussianPoly (hermiteR (n+1) * q) t = t * gaussianPoly (hermiteR n * q) t +
      gaussianPoly (hermiteR n * q.derivative) t := by
  rw [hermiteR_raise, sub_mul, mul_assoc, gaussianPoly_sub, gaussianPoly_stein, derivative_mul,
    gaussianPoly_add]
  ring

theorem hermiteGram_zero_right (n : ℕ) (t : ℝ) :
    hermiteGram n 0 t = t^n * Real.exp (t^2/2) := by
  induction n with
  | zero => simpa only [hermiteGram, hermiteR_zero, mul_one, gaussianPoly, eval_one, one_mul, pow_zero, tiltedMoment] using tiltedMoment_zero t
  | succ n ih =>
    unfold hermiteGram at *
    rw [hermiteRaise_pair, ih, hermiteR_zero]
    simp [gaussianPoly, pow_succ]
    ring

theorem hermiteGram_both_succ (n m : ℕ) (t : ℝ) :
    hermiteGram (n+1) (m+1) t = t * hermiteGram n (m+1) t +
      (m+1 : ℕ) * hermiteGram n m t := by
  unfold hermiteGram
  rw [hermiteRaise_pair, hermiteR_lower,
    show hermiteR n * (C (↑(m+1) : ℝ) * hermiteR m) = C (↑(m+1) : ℝ) * (hermiteR n * hermiteR m) by ring,
    gaussianPoly_C_mul]

/-- True orthogonality and exact factorial norm, all Hermite degrees. -/
theorem hermiteGram_zero_source (n m : ℕ) :
    hermiteGram n m 0 = if n = m then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    rw [hermiteGram_comm, hermiteGram_zero_right]
    cases m <;> simp
  | succ n ih =>
    cases m with
    | zero => rw [hermiteGram_zero_right]; simp
    | succ m =>
      rw [hermiteGram_both_succ, zero_mul, zero_add, ih m]
      by_cases h : n = m
      · subst m; simp [Nat.factorial_succ]
      · simp [h]

#print axioms gaussianPoly_stein
#print axioms hermiteGram_zero_source

end AdS5CFT4.Localization

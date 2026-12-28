import AdS5CFT4.Localization.JanusRadialCovariance
/-! Selected protected Janus pole convention: side couplings y±,
actual width b=-i(τ+−barτ-)/2. In the stipulated same-side
normalized charge-two basis the mixed connected amplitude's
modulus is sech² of half the hyperbolic coupling-space distance.
The first unequal radial degrees already mix in a nontrivial
coupling jump. This is the actual localized Gaussian readout,
not a general real-time scattering statement. -/
open Real UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.JanusRadialCorrelation
open JanusSphere TTStarRadialMeasure

lemma alpha_ne{N:ℕ}(N0:1<N):α N≠0:=by
  unfold α
  exact_mod_cast (shape_positive N0).ne'
lemma alpha_succ_ne{N:ℕ}(N0:1<N):α N+1≠0:=by
  unfold α
  exact_mod_cast (show 0<shape N+1 by have H:=shape_positive N0;positivity).ne'
def chargeTwoRelative{N:ℕ}(N0:1<N)(p q:ℍ):ℂ:=
  cov N0 (mix_pos p q) (sidePoly N 1 p.im) (sidePoly N 1 q.im)/α N
theorem relative_formula{N:ℕ}(N0:1<N)(p q:ℍ):
    chargeTwoRelative N0 p q=((p.im*q.im:ℝ):ℂ)/(mix p q)^2:=by
  unfold chargeTwoRelative
  rw [equal_charge,Complex.ofReal_mul]
  field_simp [alpha_ne N0,b_nonzero (mix_pos p q)]
theorem relative_norm{N:ℕ}(N0:1<N)(p q:ℍ):
    ‖chargeTwoRelative N0 p q‖=1/(cosh (dist p q/2))^2:=by
  rw [relative_formula,norm_div,norm_pow,Complex.norm_of_nonneg (mul_pos p.im_pos q.im_pos).le,geometry,
    div_pow,sq_sqrt (mul_pos p.im_pos q.im_pos).le]
  rw [one_div_div]

lemma mix_im(p q:ℍ):(mix p q).im=(q.re-p.re)/2:=by
  unfold mix
  rw [Complex.div_ofNat_im]
  simp [Complex.mul_im]
lemma left_width_ne{p q:ℍ}(D:p≠q):(p.im:ℂ)-mix p q≠0:=by
  intro H
  have P:=sub_eq_zero.mp H
  have R:=congrArg Complex.re P
  have I:=congrArg Complex.im P
  rw [Complex.ofReal_re,mix_re] at R
  rw [Complex.ofReal_im,mix_im] at I
  apply D
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change p.re=q.re
    linarith
  · change p.im=q.im
    linarith

theorem unequal_nonzero{N:ℕ}(N0:1<N){p q:ℍ}(D:p≠q):
    cov N0 (mix_pos p q) (sidePoly N 2 p.im) (sidePoly N 1 q.im)≠0:=by
  rw [unequal_charge]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) (alpha_ne N0)) (alpha_succ_ne N0)) (by exact_mod_cast p.im_pos.ne'))
      (by exact_mod_cast q.im_pos.ne')) (left_width_ne D)) (pow_ne_zero _ (b_nonzero (mix_pos p q)))
#print axioms relative_formula
#print axioms relative_norm
#print axioms unequal_nonzero
end AdS5CFT4.Localization.JanusRadialCorrelation

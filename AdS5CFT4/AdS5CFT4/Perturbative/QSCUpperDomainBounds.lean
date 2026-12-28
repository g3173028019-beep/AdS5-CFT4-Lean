import AdS5CFT4.Perturbative.QSCPhysicalSeedNorm
import AdS5CFT4.Perturbative.QSCActualTransferExistence

/-! Geometric bounds in the actual vertical upper
half-plane iteration. All complex-power estimates use
the original norm and principal half-shift geometry. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Real Set
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

def High(ρ:ℝ)(z:ℂ):Prop:=1<z.im ∧ ρ⁻¹<z.im

theorem high_open(ρ:ℝ):IsOpen {z:ℂ|High ρ z}:=by
  change IsOpen ({z:ℂ|1<z.im} ∩ {z:ℂ|ρ⁻¹<z.im})
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem up_im(z:ℂ)(t:ℝ):(z+(t:ℂ)*I).im=z.im+t:=by simp [Complex.add_im,Complex.mul_im]

theorem up_re(z:ℂ)(t:ℝ):(z+(t:ℂ)*I).re=z.re:=by simp [Complex.add_re,Complex.mul_re]

theorem high_up(ρ:ℝ)(z:ℂ)(Z:High ρ z)(t:ℝ)(T:0≤t):High ρ (z+(t:ℂ)*I):=by
  rcases Z with ⟨A,B⟩
  unfold High
  rw [up_im]
  exact ⟨by linarith,by linarith⟩

theorem high_rising(ρ:ℝ)(z:ℂ)(Z:High ρ z)(n:ℕ):High ρ (rising z n):=by
  simpa [rising] using high_up ρ z Z n (by positivity)

theorem im_le_norm(z:ℂ):z.im≤‖z‖:=(le_abs_self _).trans (Complex.abs_im_le_norm _)

theorem high_nonzero(ρ:ℝ)(z:ℂ)(Z:High ρ z):z≠0:=
  upper_nonzero z (by linarith [Z.1])

theorem high_norm(ρ:ℝ)(z:ℂ)(Z:High ρ z):1≤‖z‖:=le_of_lt (lt_of_lt_of_le Z.1 (im_le_norm _))

theorem high_reciprocal(ρ:ℝ)(R:0<ρ)(z:ℂ)(Z:High ρ z):‖z⁻¹‖<ρ:=by
  rw [norm_inv]
  have T:ρ⁻¹<‖z‖:=lt_of_lt_of_le Z.2 (im_le_norm z)
  have U:= (inv_lt_inv₀ (by linarith [Z.1,im_le_norm z]:0<‖z‖) (by positivity:0<ρ⁻¹)).mpr T
  simpa only [inv_inv] using U

theorem upper_up_norm(z:ℂ)(Z:0≤z.im)(t:ℝ)(T:0≤t):‖z‖≤‖z+(t:ℂ)*I‖:=by
  have A:=Complex.sq_norm z
  have B:=Complex.sq_norm (z+(t:ℂ)*I)
  rw [Complex.normSq_apply] at A B
  rw [up_im,up_re] at B
  by_contra H
  have W:‖z+(t:ℂ)*I‖<‖z‖:=lt_of_not_ge H
  nlinarith [norm_nonneg z,norm_nonneg (z+(t:ℂ)*I)]
  
theorem high_rising_bound(ρ:ℝ)(z:ℂ)(Z:High ρ z)(n:ℕ):
    ‖z‖≤‖rising z n‖ ∧ 1+(n:ℝ)≤‖rising z n‖:=by
  constructor
  · simpa [rising] using upper_up_norm z (by linarith [Z.1]) n (by positivity)
  · have A: (rising z n).im=z.im+(n:ℝ):=by simp [rising,Complex.add_im,Complex.mul_im]
    linarith [Z.1,im_le_norm (rising z n)]

#print axioms high_reciprocal
#print axioms high_rising_bound
end AdS5CFT4.Perturbative.QSC.MixedQ

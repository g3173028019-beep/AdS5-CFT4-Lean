import AdS5CFT4.Perturbative.NarainLatticeBounds

/-! Actual one-dimensional displaced Gaussian Poisson sum.
Derive the phase factor by the exact complex completion of the
Gaussian from Mathlib's measured Fourier/Poisson theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex

def shifted(a t:ℝ)(n:ℤ):ℂ:=cexp (-(Real.pi:ℂ)*(a:ℂ)*((n:ℂ)-(t:ℂ))^2)
def phased(a t:ℝ)(n:ℤ):ℂ:=cexp (-(Real.pi:ℂ)/(a:ℂ)*(n:ℂ)^2+2*(Real.pi:ℂ)*I*(n:ℂ)*(t:ℂ))

theorem shifted_factor(a t:ℝ)(n:ℤ):
    shifted a t n=cexp (-(Real.pi:ℂ)*(a:ℂ)*(t:ℂ)^2)*
      cexp (-(Real.pi:ℂ)*(a:ℂ)*(n:ℂ)^2+2*(Real.pi:ℂ)*((a:ℂ)*(t:ℂ))*(n:ℂ)):=by
  unfold shifted
  rw [←Complex.exp_add]
  congr 1
  ring

theorem transformed_factor(A T q:ℂ)(hA:A≠0):
    cexp (-(Real.pi:ℂ)*A*T^2)*
      cexp (-(Real.pi:ℂ)/A*(q+I*(A*T))^2)=
      cexp (-(Real.pi:ℂ)/A*q^2-2*(Real.pi:ℂ)*I*q*T):=by
  rw [←Complex.exp_add]
  congr 1
  field_simp [hA]
  ring_nf
  simp [Complex.I_sq]

theorem root_real {a:ℝ}(ha:0<a):
    (a:ℂ)^(1/2:ℂ)=(Real.sqrt a:ℂ):=by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]
  norm_num

theorem negative_phase_sum(a t:ℝ):
    (∑' n:ℤ,cexp (-(Real.pi:ℂ)/(a:ℂ)*(n:ℂ)^2-2*(Real.pi:ℂ)*I*(n:ℂ)*(t:ℂ)))=
    ∑' n:ℤ,phased a t n:=by
  rw [←(Equiv.neg ℤ).tsum_eq (phased a t)]
  apply tsum_congr
  intro n
  unfold phased
  simp only [Equiv.neg_apply,Int.cast_neg,neg_sq]
  congr 1
  ring

theorem poisson_shifted {a:ℝ}(ha:0<a)(t:ℝ):
    (∑' n:ℤ,shifted a t n)= (Real.sqrt a:ℂ)⁻¹*(∑' n:ℤ,phased a t n):=by
  have haC:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
  have H:=Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by simpa using ha) ((a:ℂ)*(t:ℂ))
  calc
    _ = cexp (-(Real.pi:ℂ)*(a:ℂ)*(t:ℂ)^2)*
      (∑' n:ℤ,cexp (-(Real.pi:ℂ)*(a:ℂ)*(n:ℂ)^2+2*(Real.pi:ℂ)*((a:ℂ)*(t:ℂ))*(n:ℂ))):=by
      simp_rw [shifted_factor,tsum_mul_left]
    _ = (Real.sqrt a:ℂ)⁻¹*
      (∑' n:ℤ,cexp (-(Real.pi:ℂ)/(a:ℂ)*(n:ℂ)^2-2*(Real.pi:ℂ)*I*(n:ℂ)*(t:ℂ))):=by
      rw [H,root_real ha,one_div,mul_left_comm,←tsum_mul_left]
      congr 1
      apply tsum_congr
      intro n
      exact transformed_factor (a:ℂ) (t:ℂ) (n:ℂ) haC
    _ = _ :=by rw [negative_phase_sum]

#print axioms poisson_shifted
end AdS5CFT4.Perturbative.Narain

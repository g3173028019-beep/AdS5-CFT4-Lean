import AdS5CFT4.Localization.RankJumpZeroFluxMeasure
/-! Explicit all-even-charge real Fourier readout of the physical
source Eq.(3.48), including the first strong-coupling correction.
The localization and flat protected-insertion normalization are
physical inputs; the finite integral and boundary-layer coefficient
are independently derived. Later 2023 work gives the corresponding
strong-coupling expansion. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpZeroFlux
open Sommerfeld

theorem int_cos_scaled(a:ℝ)(A:a≠0):
    (∫θ in (0:ℝ)..π/2,cos (a*θ))=sin (a*π/2)/a:=by
  rw [intervalIntegral.integral_comp_mul_left _ A,integral_cos]
  simp only [mul_zero,sin_zero,sub_zero,smul_eq_mul]
  ring

theorem classical_fourier(m:ℕ)(M:0<m):
    (∫θ in (0:ℝ)..π/2,cos (2*(m:ℝ)*θ)*cos θ)=
      -(-1:ℝ)^m/(4*(m:ℝ)^2-1):=by
  have M':1≤(m:ℝ):=by exact_mod_cast M
  have P:(2*(m:ℝ)+1)≠0:=by linarith
  have Q:(2*(m:ℝ)-1)≠0:=by linarith
  have R:(4*(m:ℝ)^2-1)≠0:=by nlinarith [sq_nonneg ((m:ℝ)-1)]
  have T(θ:ℝ):cos (2*(m:ℝ)*θ)*cos θ=
      (cos ((2*(m:ℝ)+1)*θ)+cos ((2*(m:ℝ)-1)*θ))/2:=by
    rw [show (2*(m:ℝ)+1)*θ=2*(m:ℝ)*θ+θ by ring,
      show (2*(m:ℝ)-1)*θ=2*(m:ℝ)*θ-θ by ring,cos_add,cos_sub]
    ring
  simp_rw [T]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),int_cos_scaled _ P,int_cos_scaled _ Q,
    show (2*(m:ℝ)+1)*π/2=m*π+π/2 by ring,
    show (2*(m:ℝ)-1)*π/2=m*π-π/2 by ring,
    sin_add_pi_div_two,sin_sub_pi_div_two,cos_nat_mul_pi]
  rw [←show (2*(m:ℝ)+1)*(2*(m:ℝ)-1)=4*(m:ℝ)^2-1 by ring]
  field_simp [P,Q]
  ring

theorem log_cosh(y:ℝ):log (2*cosh y)=y+fermi (2*y):=by
  rw [Real.cosh_eq]
  unfold fermi
  have E:2*((exp y+exp (-y))/2)=exp y*(1+exp (-(2*y))):=by
    rw [mul_add,mul_one,←exp_add,show y+ -(2*y) = -y by ring]
    ring
  rw [E,log_mul (exp_pos _).ne' (by positivity),log_exp]

def coef(m:ℕ):ℝ:= -2*(-1:ℝ)^m*sqrt (2*(m:ℝ))/(2^m*π)
def onePoint(m:ℕ)(g:ℝ):ℝ:=coef m*
  (∫θ in (0:ℝ)..π/2,cos (2*(m:ℝ)*θ)*log (2*cosh (2*π*g*cos θ)))
def leading(m:ℕ)(g:ℝ):ℝ:=4*g*sqrt (2*(m:ℝ))/(2^m*(4*(m:ℝ)^2-1))

theorem exact_split(m:ℕ)(M:0<m)(g:ℝ):
    onePoint m g=leading m g+coef m*halfResidual (4*π*g) m:=by
  have E:(∫θ in (0:ℝ)..π/2,cos (2*(m:ℝ)*θ)*log (2*cosh (2*π*g*cos θ)))=
      (2*π*g)*(∫θ in (0:ℝ)..π/2,cos (2*(m:ℝ)*θ)*cos θ)+halfResidual (4*π*g) m:=by
    have K(θ:ℝ):cos (2*(m:ℝ)*θ)*log (2*cosh (2*π*g*cos θ))=
        (2*π*g)*(cos (2*(m:ℝ)*θ)*cos θ)+cos (2*(m:ℝ)*θ)*fermi ((4*π*g)*cos θ):=by
      rw [log_cosh,show 2*(2*π*g*cos θ)=(4*π*g)*cos θ by ring]
      ring
    simp_rw [K]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
      (by unfold fermi;apply Continuous.intervalIntegrable;fun_prop (disch := intro x;positivity)),
      intervalIntegral.integral_const_mul,halfResidual]
  rw [onePoint,E,classical_fourier m M]
  have N:((-1:ℝ)^m)^2=1:=by rw [←pow_mul,mul_comm m 2,pow_mul];norm_num
  have M':1≤(m:ℝ):=by exact_mod_cast M
  have R:(4*(m:ℝ)^2-1)≠0:=by nlinarith [sq_nonneg ((m:ℝ)-1)]
  rw [mul_add]
  have F:coef m*((2*π*g)*(-(-1:ℝ)^m/(4*(m:ℝ)^2-1)))=leading m g:=by
    unfold coef leading
    calc
      _=(4*g*sqrt (2*(m:ℝ))/(2^m*(4*(m:ℝ)^2-1)))*((-1:ℝ)^m)^2:=by
        field_simp [pi_ne_zero,R] <;> ring
      _=_:=by rw [N,mul_one]
  rw [F]

theorem first_correction(m:ℕ)(M:0<m):
    Tendsto (fun g:ℝ=>g*(onePoint m g-leading m g)) atTop
      (𝓝 (-sqrt (2*(m:ℝ))/(24*2^m))) :=by
  have A:Tendsto (fun g:ℝ=>4*π*g) atTop atTop:=tendsto_id.const_mul_atTop (by positivity)
  have H:=((residual_limit m).comp A).const_mul (coef m/(4*π))
  have N:((-1:ℝ)^m)^2=1:=by rw [←pow_mul,mul_comm m 2,pow_mul];norm_num
  have E:coef m/(4*π)*((-1:ℝ)^m*π^2/12)=-sqrt (2*(m:ℝ))/(24*2^m):=by
    unfold coef
    calc
      _=(-sqrt (2*(m:ℝ))/(24*2^m))*((-1:ℝ)^m)^2:=by
        field_simp [pi_ne_zero] <;> ring
      _=_:=by rw [N,mul_one]
  rw [E] at H
  apply H.congr'
  filter_upwards with g
  rw [exact_split m M]
  simp only [Function.comp_apply,add_sub_cancel_left]
  field_simp [pi_ne_zero] <;> ring

#print axioms classical_fourier
#print axioms exact_split
#print axioms first_correction
end AdS5CFT4.Localization.RankJumpZeroFlux

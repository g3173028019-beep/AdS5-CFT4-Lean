import AdS5CFT4.Perturbative.FluxTubePentagonFourier
import AdS5CFT4.Perturbative.FluxTubeConformalSpin

/-! BSV arXiv:1306.2058 (17),(27),(54),(57),(58). Explicit
leading single-scalar sequential pentagon and square measure:
the independent true heptagon Fourier integral matches the
charged transition product, and its kinematic pole has precisely
the reciprocal independently measured square normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Heptagon
open Real Filter Set
open scoped Topology

def plus(u:ℂ):ℂ:=1/2+Complex.I*u
def minus(u:ℂ):ℂ:=1/2-Complex.I*u
def mu(g:ℝ)(u:ℂ):ℂ:=(g:ℂ)^2*Complex.Gamma (plus u)*Complex.Gamma (minus u)
def P(g:ℝ)(u v:ℂ):ℂ:=
    Complex.Gamma (Complex.I*(u-v))/((g:ℂ)^2*Complex.Gamma (plus u)*Complex.Gamma (minus v))

theorem plus_re(u:ℂ):(plus u).re=1/2-u.im:=by unfold plus;simp [Complex.mul_re,sub_eq_add_neg]
theorem minus_re(u:ℂ):(minus u).re=1/2+u.im:=by unfold minus;simp [Complex.mul_re]

theorem actual_sequential_binding {g:ℝ}(G:g≠0){u v:ℂ}
    (U:u.im<1/2)(V:v.im<1/2)(U':-1/2<u.im)(V':-1/2<v.im)(S:0<u.im+v.im):
    (∫ρ:ℝ,∫σ:ℝ,transformDensity (2*u) (2*v) σ ρ)=
      (1/(g:ℂ)^2)*(mu g u/2)*P g (-u) v*(mu g v/2):=by
  have A:0<(minus u).re:=by rw [minus_re];linarith
  have B:0<(minus v).re:=by rw [minus_re];linarith
  have C:=actual_tree_fourier (p:=2*u) (q:=2*v)
    (by simp [Complex.mul_im];linarith) (by simp [Complex.mul_im];linarith)
    (by simp [Complex.mul_im];linarith)
  rw [C]
  have E (z:ℂ):a (2*z)=plus z:=by unfold a plus;ring
  rw [E,E]
  unfold P mu
  rw [show plus (-u)=minus u by unfold plus minus;ring,
    show -(Complex.I*(2*u+2*v))/2=Complex.I*(-u-v) by ring]
  field_simp [Complex.ofReal_ne_zero.mpr G,Complex.Gamma_ne_zero_of_re_pos A,Complex.Gamma_ne_zero_of_re_pos B]
  <;>ring

theorem actual_mu_reflection(g u:ℝ):mu g (u:ℂ)=(π*g^2/cosh (π*u):ℝ):=by
  have A:plus (u:ℂ)=1-minus (u:ℂ):=by unfold plus minus;ring
  unfold mu
  rw [mul_assoc,mul_comm (Complex.Gamma (plus (u:ℂ))),A,Complex.Gamma_mul_Gamma_one_sub]
  unfold minus
  rw [show (π:ℂ)*(1/2-Complex.I*(u:ℂ))=(π:ℂ)/2-((π*u:ℝ):ℂ)*Complex.I by push_cast;ring,
    Complex.sin_pi_div_two_sub,Complex.cos_mul_I]
  push_cast;ring

theorem actual_mu_nonzero {g:ℝ}(G:g≠0)(u:ℝ):mu g (u:ℂ)≠0:=by
  rw [actual_mu_reflection,Complex.ofReal_ne_zero]
  exact div_ne_zero (mul_ne_zero pi_ne_zero (pow_ne_zero _ G)) (cosh_pos _).ne'

theorem actual_kinematic_pole {g:ℝ}(G:g≠0)(u:ℝ):
    Tendsto (fun w:ℂ=>w*P g (u:ℂ) ((u:ℂ)+w)) (𝓝[≠] 0) (𝓝 (Complex.I/mu g (u:ℂ))):=by
  let f:ℂ→ℂ:=fun w=>1-Complex.I*w
  let h:ℂ→ℂ:=fun w=>minus ((u:ℂ)+w)
  have F:ContinuousAt f 0:=by unfold f;fun_prop
  have H:ContinuousAt h 0:=by unfold h minus;fun_prop
  have E:f 0=1:=by simp [f]
  have E':h 0=minus (u:ℂ):=by simp [h]
  have A:=Complex.continuousAt_Gamma_one
  rw [←E] at A
  have B:ContinuousAt Complex.Gamma (h 0):=by
    apply Complex.continuousAt_Gamma
    rw [E']
    apply no_pole
    rw [minus_re,Complex.ofReal_im];norm_num
  have N:(g:ℂ)^2*Complex.Gamma (plus (u:ℂ))*Complex.Gamma (h 0)≠0:=by
    rw [E'];exact actual_mu_nonzero G u
  have C:ContinuousAt (fun w:ℂ=>Complex.I*Complex.Gamma (f w)/
      ((g:ℂ)^2*Complex.Gamma (plus (u:ℂ))*Complex.Gamma (h w))) 0:=
    (continuousAt_const.mul (A.comp F)).div (continuousAt_const.mul (B.comp H)) N
  have D:=tendsto_nhdsWithin_of_tendsto_nhds (s:=({0}ᶜ:Set ℂ)) C.tendsto
  simp only [E,E',Complex.Gamma_one,mul_one] at D
  change Tendsto _ _ (𝓝 (Complex.I/mu g (u:ℂ))) at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with w W
  have W':w≠0:=W
  have Q:-Complex.I*w≠0:=mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) W'
  have R:=Complex.Gamma_add_one (-Complex.I*w) Q
  unfold P f h
  rw [show Complex.I*((u:ℂ)-((u:ℂ)+w))=-Complex.I*w by ring,show 1-Complex.I*w=-Complex.I*w+1 by ring,R]
  have X:Complex.I*(-Complex.I*w)=w:=by rw [←mul_assoc,mul_neg,←pow_two,Complex.I_sq,neg_neg,one_mul]
  have Y:Complex.I*(-Complex.I*w*Complex.Gamma (-Complex.I*w))=w*Complex.Gamma (-Complex.I*w):=by rw [←mul_assoc,X]
  rw [Y]
  ring

#print axioms actual_sequential_binding
#print axioms actual_kinematic_pole
end AdS5CFT4.Perturbative.FluxTube.Heptagon

import AdS5CFT4.Moduli.FiniteMassRetardedWave
import Mathlib.Analysis.Complex.Trigonometric
/-! True radial dissipative current of the finite-mass ingoing
string mode, with the measured quadratic NG tension coefficient.
No UV subtraction of its actual endpoint inertia. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Complex Real
open scoped ComplexConjugate

theorem denom_norm(w zm:ℝ):
    normSq (denominator (w:ℂ) zm)=1+(w*zm)^2:=by
  simp [denominator,normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem phase_unit(w zm z:ℝ):
    conj (phase (w:ℂ) zm z)*phase (w:ℂ) zm z=1:=by
  rw [←normSq_eq_conj_mul_self]
  have H:‖phase (w:ℂ) zm z‖=1:=by
    unfold phase
    rw [Complex.norm_exp]
    norm_num [Complex.mul_re,Complex.mul_im]
  rw [←Complex.sq_norm,H]
  norm_num

theorem actual_current(w zm z:ℝ):
    conj (retarded (w:ℂ) zm z)*radialD (w:ℂ) zm z=
      ((1+Complex.I*(w:ℂ)*(z:ℂ))*((w^2*z:ℝ):ℂ))/((1+(w*zm)^2:ℝ):ℂ):=by
  unfold retarded radialD
  rw [map_div₀,map_mul,map_sub,map_one,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  calc
    _=((1+Complex.I*(w:ℂ)*(z:ℂ))*((w^2*z:ℝ):ℂ))*
      (conj (phase (w:ℂ) zm z)*phase (w:ℂ) zm z)/
      (conj (denominator (w:ℂ) zm)*denominator (w:ℂ) zm):=by push_cast;ring
    _=_:=by rw [phase_unit,mul_one,←normSq_eq_conj_mul_self,denom_norm]

theorem exact_current_im(w zm z:ℝ):
    (conj (retarded (w:ℂ) zm z)*radialD (w:ℂ) zm z).im=w^3*z^2/(1+(w*zm)^2):=by
  rw [actual_current,Complex.div_ofReal_im]
  simp [Complex.mul_im,Complex.mul_re,Complex.add_im,pow_two]
  ring

-- The quadratic NG energy current is −T L² X_t X_z/z².
-- This is its harmonic time-average via the conjugate amplitude.
def radialPower(T L w zm z:ℝ):ℝ:=
  T*L^2*w/(2*z^2)*(conj (retarded (w:ℂ) zm z)*radialD (w:ℂ) zm z).im

theorem actual_radial_power(T L w zm:ℝ){z:ℝ}(zp:0<z):
    radialPower T L w zm z=T*L^2*w^4/(2*(1+(w*zm)^2)):=by
  unfold radialPower
  rw [exact_current_im]
  field_simp [zp.ne'] <;>ring

theorem actual_force_components(T L w:ℝ){zm:ℝ}(zp:0<zm):
    (applied T L zm (w:ℂ)).re= -(mass T L zm)*w^2/(1+(w*zm)^2) ∧
    (applied T L zm (w:ℂ)).im= -(T*L^2)*w^3/(1+(w*zm)^2):=by
  rw [exact_applied_force T L zp]
  constructor
  · rw [Complex.div_re,denom_norm]
    simp [denominator,Complex.mul_re,Complex.mul_im,pow_two]
  · rw [Complex.div_im,denom_norm]
    norm_num [denominator,Complex.mul_re,Complex.mul_im,pow_two]
    unfold mass
    field_simp [zp.ne'] <;>ring

theorem physical_power_balance(T L w:ℝ){zm z:ℝ}(mp:0<zm)(zp:0<z):
    -w/2*(applied T L zm (w:ℂ)).im=radialPower T L w zm z:=by
  rw [(actual_force_components T L w mp).2,actual_radial_power T L w zm zp]
  field_simp [show (1+(w*zm)^2:ℝ)≠0 by positivity] <;>ring

theorem positive_radial_power {T L w zm z:ℝ}(Tp:0<T)(Lp:0<L)(wn:w≠0)(zp:0<z):
    0<radialPower T L w zm z:=by
  rw [actual_radial_power T L w zm zp]
  positivity

#print axioms actual_current
#print axioms actual_force_components
#print axioms actual_radial_power
#print axioms physical_power_balance
end AdS5CFT4.Moduli.FiniteMassResponse

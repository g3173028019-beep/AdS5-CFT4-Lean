import AdS5CFT4.Protected.HKLLFiniteWronskian
import AdS5CFT4.Protected.ScalarSingletonBulkNorm

/-! Time-dependent normalizable smearing and its actual signed
Klein–Gordon current on a Poincare spatial slice. No sign by
convention or radial normalization is fitted to boundary data. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex Set MeasureTheory
open scoped ComplexConjugate

def timeMode(d:ℝ)(a:FourierMode)(z t:ℝ):ℂ:=
  smear d a.v z*boundaryPhase (-a.omega) t
lemma time_mode_jet(d:ℝ)(a:FourierMode)(z t:ℝ):
    HasDerivAt (timeMode d a z) (-Complex.I*(a.omega:ℂ)*timeMode d a z t) t:=by
  have H:=(phase_first (-a.omega) t).const_mul (smear d a.v z)
  convert H using 1
  · rfl
  · unfold timeMode;push_cast;ring
lemma time_mode_norm(d:ℝ)(hd:3<d)(a:FourierMode)(z t:ℝ):
    ‖timeMode d a z t‖^2=realMode d a z^2:=by
  unfold timeMode boundaryPhase
  rw [mode_is_real d hd a z,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  have R:(Complex.I*((-a.omega:ℝ):ℂ)*(t:ℂ)).re=0:=by simp [Complex.mul_re]
  rw [R,Real.exp_zero,mul_one,sq_abs]
def modeCurrent(d:ℝ)(a:FourierMode)(z t:ℝ):ℂ:=
  Complex.I*(conj (timeMode d a z t)*deriv (timeMode d a z) t-
       timeMode d a z t*conj (deriv (timeMode d a z) t))
theorem actual_time_current(d:ℝ)(hd:3<d)(a:FourierMode)(z t:ℝ):
    modeCurrent d a z t=(2*a.omega*realMode d a z^2:ℝ):=by
  rw [modeCurrent,(time_mode_jet d a z t).deriv]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  have N:conj (timeMode d a z t)*timeMode d a z t=(realMode d a z^2:ℝ):=by
    rw [mul_comm,Complex.mul_conj',←Complex.ofReal_pow,time_mode_norm d hd]
  calc _=2*(a.omega:ℂ)*(conj (timeMode d a z t)*timeMode d a z t):=by
         linear_combination (-2*(a.omega:ℂ)*(conj (timeMode d a z t)*timeMode d a z t))*Complex.I_mul_I
       _=_:=by rw [N];push_cast;ring
def modeDensity(L d:ℝ)(a:FourierMode)(z t:ℝ):ℝ:=
  AdS5CFT4.Protected.ScalarKL.sliceVolume L z*AdS5CFT4.Protected.ScalarKL.unitTimeNormal L z*(modeCurrent d a z t).re
theorem actual_KG_density(L d:ℝ)(hL:0<L)(hd:3<d)(a:FourierMode)(z t:ℝ)(hz:0<z):
    modeDensity L d a z t=2*a.omega*L^3*pairWeight d a a z:=by
  rw [modeDensity,AdS5CFT4.Protected.ScalarKL.volume_read,AdS5CFT4.Protected.ScalarKL.unitTimeNormal,
    actual_time_current d hd a z t,Complex.ofReal_re,pairWeight]
  field_simp [hL.ne',hz.ne'] <;> ring
theorem positive_norm_density(L d:ℝ)(hL:0<L)(hd:3<d)(a:FourierMode)(hω:0<a.omega)(z t:ℝ)(hz:0<z):
    0≤modeDensity L d a z t:=by
  rw [actual_KG_density L d hL hd a z t hz,pairWeight,mul_assoc (z⁻¹^3),←sq]
  positivity
theorem nonzero_positive_norm(L d:ℝ)(hL:0<L)(hd:3<d)(a:FourierMode)(hω:0<a.omega)(z t:ℝ)(hz:0<z)
    (hne:realMode d a z≠0):0<modeDensity L d a z t:=by
  rw [actual_KG_density L d hL hd a z t hz,pairWeight]
  have W:0<z⁻¹^3*realMode d a z*realMode d a z:=by
    rw [mul_assoc,←sq];exact mul_pos (by positivity) (sq_pos_of_ne_zero hne)
  exact mul_pos (by positivity) W
#print axioms actual_time_current
#print axioms actual_KG_density
#print axioms nonzero_positive_norm
end AdS5CFT4.Protected.HKLL

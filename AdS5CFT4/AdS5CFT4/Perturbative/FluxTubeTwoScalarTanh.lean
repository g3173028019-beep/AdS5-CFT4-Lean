import AdS5CFT4.Perturbative.FluxTubeScalarFourier
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Independent actual rapidity derivative Fourier transform for
the BSV two-scalar singlet integral. Whole-line integration by
parts follows from integrability of both the field and its
derivative, not a formal dropped boundary contribution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Filter

def tanhWeight(u:ℝ):ℂ:=(Real.tanh (π*u):ℂ)*bornWeight u

theorem tanhWeight_norm(u:ℝ):‖tanhWeight u‖≤‖bornWeight u‖:=by
  rw [tanhWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_lt_one _).le

theorem tanhWeight_L1:Integrable tanhWeight:=by
  exact bornWeight_L1.norm.mono' (by unfold tanhWeight bornWeight;simp_rw [Real.tanh_eq_sinh_div_cosh];fun_prop)
    (ae_of_all _ tanhWeight_norm)

theorem tanh_wave_L1(σ:ℝ):Integrable (fun u:ℝ=>tanhWeight u*wave (2*u) σ):=by
  apply tanhWeight_L1.norm.mono' (by unfold tanhWeight bornWeight wave;simp_rw [Real.tanh_eq_sinh_div_cosh];fun_prop)
  filter_upwards with u
  rw [norm_mul,wave_norm,mul_one]

theorem bornWeight_derivative(u:ℝ):HasDerivAt bornWeight (-(π:ℂ)*tanhWeight u) u:=by
  have D:=((hasDerivAt_id u).const_mul π).cosh.const_mul 2
  have B:2*cosh (π*u)≠0:=mul_ne_zero (by norm_num) (cosh_pos _).ne'
  have H:HasDerivAt (fun t:ℝ=>1/(2*cosh (π*t)))
      (-π*Real.tanh (π*u)*(1/(2*cosh (π*u)))) u:=by
    convert (hasDerivAt_const u (1:ℝ)).div D B using 1
    · rfl
    · rw [Real.tanh_eq_sinh_div_cosh]
      simp only [Pi.mul_apply,id_eq]
      field_simp [(cosh_pos (π*u)).ne']
      ring
  convert H.ofReal_comp using 1
  · rfl
  · unfold tanhWeight bornWeight
    push_cast
    ring

theorem wave_frequency_derivative(u σ:ℝ):
    HasDerivAt (fun t=>wave (2*t) σ) ((2*(σ:ℂ)*Complex.I)*wave (2*u) σ) u:=by
  have A:=(((hasDerivAt_id u).const_mul 2).mul_const σ).ofReal_comp.const_mul Complex.I
  convert A.cexp using 1
  · rfl
  · unfold wave
    simp only [Pi.mul_apply,id_eq]
    push_cast
    ring

theorem bornWave_derivative(u σ:ℝ):
    HasDerivAt (fun t=>bornWeight t*wave (2*t) σ)
      (-(π:ℂ)*(tanhWeight u*wave (2*u) σ)+
        (2*(σ:ℂ)*Complex.I)*(bornWeight u*wave (2*u) σ)) u:=by
  convert (bornWeight_derivative u).mul (wave_frequency_derivative u σ) using 1 <;> ring

def tanhFourier(σ:ℝ):ℂ:=∫u:ℝ,tanhWeight u*wave (2*u) σ

theorem tanh_fourier_actual(σ:ℝ):tanhFourier σ=(2*(σ:ℂ)*Complex.I/(π:ℂ))*(profile σ:ℂ):=by
  have A:Integrable (fun u=> -(π:ℂ)*(tanhWeight u*wave (2*u) σ)):=
    (tanh_wave_L1 σ).const_mul _
  have B:Integrable (fun u=>(2*(σ:ℂ)*Complex.I)*(bornWeight u*wave (2*u) σ)):=
    (born_wave_L1 σ).const_mul _
  have H:=integral_eq_zero_of_hasDerivAt_of_integrable
    (fun u=>bornWave_derivative u σ) (A.add B) (born_wave_L1 σ)
  rw [integral_add A B,integral_const_mul,integral_const_mul] at H
  change -(π:ℂ)*tanhFourier σ+(2*(σ:ℂ)*Complex.I)*born σ=0 at H
  rw [actual_tree_measure] at H
  calc
    _=(2*(σ:ℂ)*Complex.I*(profile σ:ℂ))/(π:ℂ):=by
      apply (eq_div_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).2
      linear_combination -H
    _=_:=by ring

#print axioms tanh_fourier_actual
end AdS5CFT4.Perturbative.FluxTube

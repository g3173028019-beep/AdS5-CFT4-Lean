import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Actual unit-frequency canonical quadrature oscillator: normalized
ground wave exp(-q²/2)/√√π, real derivative/Hamiltonian verification
Hψ=ψ/2. Its measured position or momentum quadrature Gaussian has the
literal characteristic function exp(-k²/4). No assumption of a
Gaussian shape assigned to a string without a mode calculation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringSpread
open Real MeasureTheory Complex Filter Set
open scoped ENNReal NNReal

def groundWave(q:ℝ):ℝ:=Real.exp (-q^2/2)/Real.sqrt (Real.sqrt Real.pi)
def density(q:ℝ):ℝ:=Real.exp (-q^2)/Real.sqrt Real.pi
def densityNN(q:ℝ):ℝ≥0:=⟨density q,by unfold density;positivity⟩
def oscMeasure:Measure ℝ:=volume.withDensity (fun x=>(densityNN x:ℝ≥0∞))

theorem ground_jet(q:ℝ):HasDerivAt groundWave (-q*groundWave q) q:=by
  unfold groundWave
  apply ((((hasDerivAt_pow 2 q).neg.div_const 2).exp).div_const (Real.sqrt (Real.sqrt Real.pi))).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem ground_second(q:ℝ):HasDerivAt (fun x=> -x*groundWave x) ((q^2-1)*groundWave q) q:=by
  apply ((hasDerivAt_id q).neg.mul (ground_jet q)).congr_deriv
  simp [id_eq]
  ring

def oscillatorH (ψ:ℝ→ℝ)(q:ℝ):ℝ:=-(deriv (deriv ψ) q)/2+q^2*ψ q/2

theorem ground_eigen(q:ℝ):oscillatorH groundWave q=groundWave q/2:=by
  have E:deriv groundWave=fun x=> -x*groundWave x:=funext fun x=>(ground_jet x).deriv
  unfold oscillatorH
  rw [E,(ground_second q).deriv]
  ring

theorem ground_density(q:ℝ):groundWave q^2=density q:=by
  unfold groundWave density
  rw [div_pow,Real.sq_sqrt (sqrt_nonneg Real.pi),←Real.exp_nat_mul]
  congr 1
  ring

theorem density_cont:Continuous density:=by unfold density;fun_prop
theorem densityNN_meas:Measurable densityNN:=by
  have E:densityNN=fun x=>Real.toNNReal (density x):=by
    funext x
    apply NNReal.eq
    change density x=(Real.toNNReal (density x):ℝ)
    exact (Real.coe_toNNReal _ (by unfold density;positivity)).symm
  rw [E]
  exact density_cont.measurable.real_toNNReal

theorem density_integrable:Integrable density volume:=by
  unfold density
  have H:Integrable (fun x:ℝ=>Real.exp (-1*x^2)/Real.sqrt Real.pi) volume:=
    (integrable_exp_neg_mul_sq (by norm_num:0<(1:ℝ))).div_const (Real.sqrt Real.pi)
  simpa using H

theorem density_mass:(∫x,density x)=1:=by
  unfold density
  rw [integral_div,show (fun x:ℝ=>Real.exp (-x^2))=fun x=>Real.exp (-1*x^2) by
    funext x;congr 1;ring,integral_gaussian]
  norm_num
  exact (sqrt_pos.mpr Real.pi_pos).ne'

theorem osc_probability:oscMeasure univ=1:=by
  unfold oscMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  have E:(fun x=>(densityNN x:ℝ≥0∞))=fun x=>ENNReal.ofReal (density x):=by
    funext x
    rw [←ENNReal.ofReal_coe_nnreal]
    rfl
  rw [E,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal density_integrable
    (Eventually.of_forall fun x=>(densityNN x).property),density_mass,ENNReal.ofReal_one]

instance : IsProbabilityMeasure oscMeasure:=⟨osc_probability⟩

def charOsc (k:ℝ):ℂ:=∫ x,Complex.exp (Complex.I*(k:ℂ)*(x:ℂ)) ∂oscMeasure

theorem osc_char (k:ℝ):charOsc k=((Real.exp (-k^2/4):ℝ):ℂ):=by
  have G:(∫ x:ℝ,Complex.exp (Complex.I*(k:ℂ)*(x:ℂ))*Complex.exp (-((x:ℂ)^2)))=
      (Real.sqrt Real.pi:ℂ)*Complex.exp (-(k:ℂ)^2/4):=by
    have H:=fourierIntegral_gaussian (b:=(1:ℂ)) (by norm_num) (k:ℂ)
    simp only [neg_one_mul,div_one,mul_one] at H
    rw [H]
    congr 1
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  unfold charOsc oscMeasure
  rw [integral_withDensity_eq_integral_smul densityNN_meas]
  have E(x:ℝ):(densityNN x) • Complex.exp (Complex.I*(k:ℂ)*(x:ℂ))=
      (Real.sqrt Real.pi:ℂ)⁻¹*(Complex.exp (Complex.I*(k:ℂ)*(x:ℂ))*Complex.exp (-((x:ℂ)^2))):=by
    rw [NNReal.smul_def,Complex.real_smul]
    change (density x:ℂ)*Complex.exp (Complex.I*(k:ℂ)*(x:ℂ))=_
    unfold density
    push_cast
    ring
  simp_rw [E]
  rw [integral_const_mul,G]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr Real.pi_pos).ne']
  <;>ring

#print axioms ground_eigen
#print axioms ground_density
#print axioms osc_probability
#print axioms osc_char
end AdS5CFT4.Perturbative.StringSpread

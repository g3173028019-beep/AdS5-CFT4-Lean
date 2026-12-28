import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Independently measure the Gaussian momentum normalization in
Dabholkar–Putrov–Witten 2004.14387 (4.25) and the normalized S² part
of the WZ boundary flux (4.36). The physical (0,1) supercurrent
identity, target truncation, oscillator determinants and chosen
odd-fermion orientation remain the explicit inputs of (4.32),(4.37). -/
namespace AdS5CFT4.Localization.VWCP2
open Real Complex MeasureTheory intervalIntegral

noncomputable def momentum (y:ℝ) := ∫p:ℝ,Real.exp (-2*Real.pi*y*p^2)/(2*Real.pi)

theorem measured_momentum_sq {y:ℝ} (hy:0<y) :
    (momentum y)^2=1/(8*Real.pi^2*y) := by
  unfold momentum
  rw [MeasureTheory.integral_div,show (∫p:ℝ,Real.exp (-2*Real.pi*y*p^2))=Real.sqrt (Real.pi/(2*Real.pi*y)) by
    convert integral_gaussian (2*Real.pi*y) using 1 <;> congr 1 <;> ring,
    div_pow,Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_pos.ne',hy.ne']
  ring

noncomputable def unitSphere2 : ℝ :=
  (2*Real.pi)/(4*Real.pi)*(∫ θ in (0:ℝ)..Real.pi,Real.sin θ)

theorem unit_sphere_integral : unitSphere2=1 := by
  unfold unitSphere2
  rw [integral_sin,Real.cos_zero,Real.cos_pi]
  field_simp [Real.pi_pos.ne']
  ring

noncomputable def wzPeriod : ℝ :=
  (1/2)*4*Real.pi*3*unitSphere2*((2*Real.pi*Real.sqrt 2)/Real.sqrt 2)

theorem measured_wz_period : wzPeriod=12*Real.pi^2 := by
  unfold wzPeriod
  rw [unit_sphere_integral]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  ring

noncomputable def ferPhase (d:ℕ) : ℂ := Complex.exp ((Real.pi:ℂ)*Complex.I*(d:ℂ)/4)

theorem phase_pair : ferPhase 1*ferPhase 3= -1 := by
  unfold ferPhase
  rw [←Complex.exp_add,show (Real.pi:ℂ)*Complex.I*(↑(1:ℕ):ℂ)/4+
    (Real.pi:ℂ)*Complex.I*(↑(3:ℕ):ℂ)/4=(Real.pi:ℂ)*Complex.I by push_cast;ring]
  exact Complex.exp_pi_mul_I

noncomputable def boundarySupercurrent (y:ℝ) (η θ:ℂ) :=
  -Complex.I*(wzPeriod:ℂ)*ferPhase 3*((momentum y)^2:ℝ)/η^2*
    (θ/(2*(Real.pi:ℂ)*(Real.sqrt 2:ℂ)))

noncomputable def sigmaAnomaly (y:ℝ) (η θ:ℂ) :=
  (-ferPhase 1/((Real.sqrt (8*y):ℂ)*η))*boundarySupercurrent y η θ

theorem sigma_measured_factor {y:ℝ} (hy:0<y) {η:ℂ} (hη:η≠0) (θ:ℂ) :
    sigmaAnomaly y η θ= -Complex.I*3*θ/
      (16*(Real.pi:ℂ)*(y*Real.sqrt y:ℝ)*η^3) := by
  have S8 : Real.sqrt (8*y)=2*Real.sqrt 2*Real.sqrt y := by
    rw [Real.sqrt_mul (by norm_num:0≤(8:ℝ)),show Real.sqrt (8:ℝ)=2*Real.sqrt 2 by
      rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num:0≤(4:ℝ)),show Real.sqrt (4:ℝ)=2 by norm_num]]
  have E : ((Real.sqrt 2:ℝ):ℂ)^2=2 := by exact_mod_cast (Real.sq_sqrt (by norm_num:0≤(2:ℝ)))
  have hπ:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hY:(y:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hy.ne'
  have hS:((Real.sqrt y:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  have h2:((Real.sqrt 2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  calc
    _ = (ferPhase 1*ferPhase 3)*Complex.I*3*θ/
        (8*(Real.pi:ℂ)*(y*Real.sqrt y:ℝ)*((Real.sqrt 2:ℝ):ℂ)^2*η^3) := by
      unfold sigmaAnomaly boundarySupercurrent
      rw [measured_wz_period,measured_momentum_sq hy,S8]
      push_cast
      field_simp [hπ,hY,hS,h2,hη]
      ring
    _ = _ := by rw [phase_pair,E];ring

#print axioms measured_momentum_sq
#print axioms measured_wz_period
#print axioms sigma_measured_factor
end AdS5CFT4.Localization.VWCP2

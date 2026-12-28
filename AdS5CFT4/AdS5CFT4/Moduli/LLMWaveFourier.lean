import AdS5CFT4.Moduli.LLMWaveDivergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Genuine Fourier jets of the time-azimuth factor, with sign fixed
by the original stationary LLM shift dt+Vφ dφ. The cross term
comes from the actual inverse matrix, not a fitted frequency. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real Complex
open scoped Matrix Topology

def wavePhase(k t:ℝ):ℂ:=Complex.exp (Complex.I*(k:ℂ)*(t:ℂ))
def phase(ω m t φ:ℝ):ℂ:=wavePhase (-ω) t*wavePhase m φ
def mode(ω m:ℝ)(u:Radial):Field:=fun t φ r y=>phase ω m t φ*u r y

def kt(ω:ℝ):ℂ:=-Complex.I*(ω:ℂ)
def kφ(m:ℝ):ℂ:=Complex.I*(m:ℂ)

theorem wave_phase_jet(k t:ℝ):HasDerivAt (wavePhase k) (Complex.I*(k:ℂ)*wavePhase k t) t:=by
  have H:=((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I*(k:ℂ))).cexp
  convert H using 1
  · funext s;rfl
  · unfold wavePhase;simp;ring

theorem phase_time(ω m t φ:ℝ):HasDerivAt (fun s=>phase ω m s φ) (kt ω*phase ω m t φ) t:=by
  apply ((wave_phase_jet (-ω) t).mul_const (wavePhase m φ)).congr_deriv
  unfold kt phase;push_cast;ring

theorem phase_azimuth(ω m t φ:ℝ):HasDerivAt (phase ω m t) (kφ m*phase ω m t φ) φ:=by
  apply ((wave_phase_jet m φ).const_mul (wavePhase (-ω) t)).congr_deriv
  unfold kφ phase;ring

theorem dt_mode(ω m:ℝ)(u:Radial)(t φ r y:ℝ):
    dt (mode ω m u) t φ r y=kt ω*mode ω m u t φ r y:=by
  unfold dt mode
  rw [((phase_time ω m t φ).mul_const (u r y)).deriv]
  ring

theorem dφ_mode(ω m:ℝ)(u:Radial)(t φ r y:ℝ):
    dφ (mode ω m u) t φ r y=kφ m*mode ω m u t φ r y:=by
  unfold dφ mode
  rw [((phase_azimuth ω m t φ).mul_const (u r y)).deriv]
  ring

theorem dr_mode(ω m:ℝ)(u:Radial)(t φ r y:ℝ)(h:DifferentiableAt ℝ (fun s=>u s y) r):
    dr (mode ω m u) t φ r y=phase ω m t φ*deriv (fun s=>u s y) r:=by
  unfold dr mode;exact deriv_const_mul _ h

theorem dy_mode(ω m:ℝ)(u:Radial)(t φ r y:ℝ)(h:DifferentiableAt ℝ (u r) y):
    dy (mode ω m u) t φ r y=phase ω m t φ*deriv (u r) y:=by
  unfold dy mode;exact deriv_const_mul _ h

def frequencyPotential(A r V ω m:ℝ):ℝ:=ω^2/A^2-(m+ω*V)^2/r^2

theorem actual_frequency_weight(A V:Profile)(r y ω m:ℝ)(An:A r y≠0)(rn:r≠0):
    (timeCoeff A V r y:ℂ)*kt ω^2+2*(mixedCoeff V r y:ℂ)*(kt ω*kφ m)+
      (azimuthCoeff r y:ℂ)*kφ m^2=(spaceCoeff r y*frequencyPotential (A r y) r (V r y) ω m:ℝ):=by
  have E₁:kt ω^2= -((ω:ℂ)^2):=by unfold kt;rw [mul_pow,neg_pow,even_two.neg_pow,Complex.I_sq];ring
  have E₂:kφ m^2= -((m:ℂ)^2):=by unfold kφ;rw [mul_pow,Complex.I_sq];ring
  have E₃:kt ω*kφ m=(ω:ℂ)*(m:ℂ):=by
    unfold kt kφ
    calc _= -Complex.I^2*(ω:ℂ)*(m:ℂ):=by ring
         _=_:=by rw [Complex.I_sq];ring
  rw [E₁,E₂,E₃]
  unfold timeCoeff mixedCoeff azimuthCoeff spaceCoeff frequencyPotential
  push_cast
  field_simp [show (A r y:ℂ)≠0 by exact_mod_cast An,show (r:ℂ)≠0 by exact_mod_cast rn] <;>ring

#print axioms phase_time
#print axioms phase_azimuth
#print axioms actual_frequency_weight
end AdS5CFT4.Moduli.LLM.Wave

import AdS5CFT4.Perturbative.GiantMagnonFluctSpinEnds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! # Graded one-loop continuum density of the stationary giant magnon.
Use the standard soliton scattering density dδ/dk/(2π), physical
multiplicities 4 AdS free, 4 sphere, 8 GS fermions, and common
unit-mass dispersion. Those and exclusion/treatment of collective
coordinates are the semiclassical quantization inputs. We prove
the true logarithmic derivative cancellation of the actual
transmission amplitudes and hence every common-cutoff continuum
energy readout vanishes. No finite-volume or full determinant
regularization assertion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Fluct
open Complex Real MeasureTheory Set Filter
open scoped Topology Interval

theorem omega_jet (k : ℝ) : HasDerivAt omega (k/omega k) k := by
  have A:=((hasDerivAt_id k).pow 2).const_add (1:ℝ)
  have D:=(Real.hasDerivAt_sqrt (show 1+k^2≠0 by positivity)).comp k A
  apply D.congr_deriv
  unfold omega
  field_simp [(omega_pos k).ne']
  <;>simp <;>ring

theorem Bdiff (k : ℝ) : DifferentiableAt ℝ Bamp k := by
  have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k (hasDerivAt_id' k)
  have E:=((D.const_add I).div (D.sub_const I) (minus_ne k)).differentiableAt
  convert E using 1
  funext x
  simp [Bamp,Function.comp_def,Pi.div_apply,add_comm]
theorem Fdiff (k : ℝ) : DifferentiableAt ℝ Famp k := by
  have D:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k (hasDerivAt_id' k)
  have O:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k (omega_jet k)
  have N:(omega k:ℂ)+(k:ℂ)-I≠0:=by exact_mod_cast minus_ne (omega k+k)
  have E:=(((O.add D).const_add I).div ((O.add D).sub_const I) N).differentiableAt
  convert E using 1
  funext x
  simp [Famp,Function.comp_def,Pi.div_apply,Pi.add_apply,add_comm,add_left_comm]

def phaseDensity (T : ℝ→ℂ) (k : ℝ) : ℝ := (deriv T k/T k).im/(2*Real.pi)

theorem logDeriv_square (k : ℝ) :
    deriv Bamp k/Bamp k=2*(deriv Famp k/Famp k) := by
  have E : Bamp=fun k=>Famp k^2 := funext fun k=>(actual_phase_square k).symm
  have C:=((Fdiff k).hasDerivAt.pow 2).deriv
  have J:deriv Bamp k=2*Famp k*deriv Famp k := by
    rw [E]
    change deriv (Famp^2) k=_
    rw [C]
    norm_num
  rw [J,←actual_phase_square]
  field_simp [Famp_ne k]

theorem density_relation (k : ℝ) :
    phaseDensity Bamp k=2*phaseDensity Famp k := by
  unfold phaseDensity
  rw [logDeriv_square k]
  simp [Complex.mul_im]
  ring

/-- Spin-frame multiplying constant independent of momentum:
even an opposite branch choice cannot change the scattering density. -/
theorem constant_phase (T : ℝ→ℂ) (k : ℝ) (D : DifferentiableAt ℝ T k)
    (c : ℂ) (C : c≠0) (N : T k≠0) :
    phaseDensity (fun x=>c*T x) k=phaseDensity T k := by
  unfold phaseDensity
  rw [(D.hasDerivAt.const_mul c).deriv]
  have E:c*deriv T k/(c*T k)=deriv T k/T k := by field_simp [C,N]
  rw [E]

theorem restored_density (s : ℂ) (k : ℝ) :
    phaseDensity (fun x=>Complex.exp (-I*s*(Real.pi/2:ℝ))*Famp x) k=
      phaseDensity Famp k :=
  constant_phase _ k (Fdiff k) _ (Complex.exp_ne_zero _) (Famp_ne k)

theorem second_component_density (k : ℝ) :
    phaseDensity (fun x=>(-1:ℂ)*Famp x) k=phaseDensity Famp k :=
  constant_phase _ k (Fdiff k) _ (by norm_num) (Famp_ne k)

def totalDensity (k : ℝ) : ℝ := 4*phaseDensity (fun _=>1) k+
    4*phaseDensity Bamp k-8*phaseDensity Famp k

theorem actual_graded_density (k : ℝ) : totalDensity k=0 := by
  unfold totalDensity
  rw [density_relation k]
  simp [phaseDensity]
  ring

def continuumEnergy (a b : ℝ) : ℝ :=
  ∫ k in a..b, omega k*totalDensity k/2

theorem actual_one_loop_continuum (a b : ℝ) : continuumEnergy a b=0 := by
  unfold continuumEnergy
  simp_rw [actual_graded_density,mul_zero,zero_div,intervalIntegral.integral_zero]

end AdS5CFT4.Perturbative.GiantMagnon.Fluct
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.actual_graded_density
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Fluct.actual_one_loop_continuum

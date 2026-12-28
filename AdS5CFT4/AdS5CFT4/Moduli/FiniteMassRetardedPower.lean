import AdS5CFT4.Moduli.FiniteMassRetardedFlux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! True phase-averaged work at the finite endpoint and equality
with the outgoing worldsheet energy flux. Low frequency is the
radiation coefficient; no renormalized zero-cutoff fiction. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Real MeasureTheory Filter
open scoped Interval Topology

def oscillation(w A t:ℝ):ℝ:=A*cos (w*t)

theorem actual_velocity(w A t:ℝ):
    HasDerivAt (oscillation w A) (-A*w*sin (w*t)) t:=by
  convert (((hasDerivAt_id' t).const_mul w).cos.const_mul A) using 1
  · funext s;unfold oscillation;ring_nf
  · ring

def phaseForce(T L zm w A θ:ℝ):ℝ:=
  ((A:ℂ)*applied T L zm (w:ℂ)*Complex.exp (-((θ:ℂ)*Complex.I))).re

theorem force_read(T L zm w A θ:ℝ):
    phaseForce T L zm w A θ=A*((applied T L zm (w:ℂ)).re*cos θ+
      (applied T L zm (w:ℂ)).im*sin θ):=by
  unfold phaseForce
  rw [←neg_mul,←Complex.ofReal_neg,Complex.exp_ofReal_mul_I]
  simp [Complex.mul_re,Complex.mul_im,←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring

def averagePower(T L zm w A:ℝ):ℝ:= (∫θ in (0:ℝ)..2*π,
  phaseForce T L zm w A θ*(-A*w*sin θ))/(2*π)

theorem actual_average(T L zm w A:ℝ):
    averagePower T L zm w A= -A^2*w/2*(applied T L zm (w:ℂ)).im:=by
  let k:=applied T L zm (w:ℂ)
  have E(θ:ℝ):phaseForce T L zm w A θ*(-A*w*sin θ)=
    (-A^2*w*k.re)*(sin θ*cos θ)+(-A^2*w*k.im)*sin θ^2:=by rw [force_read];dsimp [k];ring
  unfold averagePower
  simp_rw [E]
  have C:Continuous (fun θ:ℝ=>sin θ*cos θ):=by fun_prop
  have C2:Continuous (fun θ:ℝ=>sin θ^2):=by fun_prop
  rw [intervalIntegral.integral_add ((C.const_mul (-A^2*w*k.re)).intervalIntegrable 0 (2*π))
    ((C2.const_mul (-A^2*w*k.im)).intervalIntegrable 0 (2*π)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_sin_mul_cos₁,integral_sin_sq]
  norm_num
  field_simp [Real.pi_ne_zero]
  ring

theorem average_matches_flux(T L w A:ℝ){zm z:ℝ}(mp:0<zm)(zp:0<z):
    averagePower T L zm w A=A^2*radialPower T L w zm z:=by
  rw [actual_average,←physical_power_balance T L w mp zp]
  ring

theorem low_frequency_radiation(T L A:ℝ){zm:ℝ}(mp:0<zm)(An:A≠0):
    Tendsto (fun w:ℝ=>averagePower T L zm w A/(A^2*w^4)) (𝓝[≠] 0) (𝓝 (T*L^2/2)):=by
  have C:Continuous (fun w:ℝ=>T*L^2/(2*(1+(w*zm)^2))):=
    continuous_const.div (by fun_prop : Continuous (fun w:ℝ=>2*(1+(w*zm)^2))) (fun w=>by
      change (2*(1+(w*zm)^2):ℝ) ≠ 0
      positivity)
  have P:=C.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  norm_num at P
  apply P.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [average_matches_flux T L w A mp mp,actual_radial_power T L w zm mp]
  have wn : w ≠ 0 := hw
  field_simp [An,wn] <;>ring

#print axioms actual_average
#print axioms average_matches_flux
#print axioms low_frequency_radiation
end AdS5CFT4.Moduli.FiniteMassResponse

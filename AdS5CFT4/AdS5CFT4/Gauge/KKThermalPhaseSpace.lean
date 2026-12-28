import AdS5CFT4.Gauge.KKThermalOptical
import AdS5CFT4.Gauge.KKThermalLeading
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! Independently normalized ordinary 9D local phase-space
Boltzmann trace. The 128 physical polarizations of either
statistics are the standard massless ten-dimensional type IIB
little-group input. The Weyl coefficient is *calculated* from
the original global metric's optical volume and the measured
nine-dimensional momentum sphere. Not string or black-hole
high-temperature equilibrium thermodynamics. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKThermal
open Real MeasureTheory Set Filter
open AdS5CFT4.Gauge.RP5KK (cutoff)
open scoped Topology
theorem boltzmann_radial {β:ℝ}(hβ:0<β):
    (∫p in Ioi (0:ℝ),p^8*exp (-β*p))=40320/β^9:=by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=9) (r:=β) (by norm_num) hβ
  norm_num [Real.Gamma_nat_eq_factorial] at H
  have E:(∫p in Ioi (0:ℝ),p^8*exp (-β*p))=
      ∫p in Ioi (0:ℝ),p^8*exp (-(β*p)):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp
    change p^8*exp (-β*p)=p^8*exp (-(β*p))
    rw [show -β*p= -(β*p) by ring]
  rw [E,H]
  ring
def phaseSpaceTrace(even:Bool)(β:ℝ):ℝ:=
    128*opticalVolume/(step even:ℝ)*angularVolume 9/(2*π)^9*
      (∫p in Ioi (0:ℝ),p^8*exp (-β*p))
theorem true_optical_trace(even:Bool){β:ℝ}(hβ:0<β):
    β^9*phaseSpaceTrace even β=256/(step even:ℝ):=by
  rw [phaseSpaceTrace,actual_optical_volume,s8_volume,boltzmann_radial hβ]
  cases even <;>norm_num [step] <;>field_simp [Real.pi_ne_zero,hβ.ne'] <;>ring
theorem independent_trace_matching(even:Bool):
    Tendsto (fun t:ℝ=>(4*t)^9*(ZB even (cutoff t)-phaseSpaceTrace even (4*t)))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t:ℝ=>(4*t)^9*(ZF even (cutoff t)-phaseSpaceTrace even (4*t)))
      (𝓝[>] 0) (𝓝 0):=by
  have P:Tendsto (fun t:ℝ=>(4*t)^9*phaseSpaceTrace even (4*t)) (𝓝[>] 0)
      (𝓝 (256/(step even:ℝ))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    exact (true_optical_trace even (by positivity:0<4*t)).symm
  have E:=actual_bose_fermi_leading even
  constructor
  · have H:=E.1.sub P
    rw [sub_self] at H
    apply H.congr'
    filter_upwards with t
    ring
  · have H:=E.2.sub P
    rw [sub_self] at H
    apply H.congr'
    filter_upwards with t
    ring
#print axioms boltzmann_radial
#print axioms true_optical_trace
#print axioms independent_trace_matching
end AdS5CFT4.Gauge.KKThermal

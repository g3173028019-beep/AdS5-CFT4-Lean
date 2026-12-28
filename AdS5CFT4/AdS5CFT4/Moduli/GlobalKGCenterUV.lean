import AdS5CFT4.Moduli.GlobalKGCenter
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! Compare the actual short proper-distance normalization of the
convergent selected global mode sum with the independently integrated
unit-source radial flux in Euclidean flat five-dimensional space. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real MeasureTheory Metric Set Filter
open scoped Topology

theorem center_short_ratio:Tendsto (fun s:ℝ=>(1-exp (-2*s))/s) (𝓝[>]0) (𝓝 2):=by
  have d:HasDerivAt (fun s:ℝ=>1-exp (-2*s)) 2 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (-2)).exp.const_sub 1)
  have z:=d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have e:slope (fun s:ℝ=>1-exp (-2*s)) 0=(fun s:ℝ=>(1-exp (-2*s))/s):=by
    funext s;simp [slope_def_field]
  rw [e] at z
  exact z

theorem center_UV_normalization {L Δ:ℝ}(lp:0<L)(hp:2≤Δ):
    Tendsto (fun s:ℝ=>(L*s)^3*centerModeSum L Δ s) (𝓝[>]0) (𝓝 (1/(8*π^2))):=by
  have c:Continuous (fun s:ℝ=>exp (-Δ*s)*(Δ-1+(3-Δ)*exp (-2*s))):=by fun_prop
  have a:Tendsto (fun s:ℝ=>exp (-Δ*s)*(Δ-1+(3-Δ)*exp (-2*s))) (𝓝[>]0) (𝓝 2):=by
    convert (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) using 1
    norm_num <;>ring
  have b: Tendsto (fun s:ℝ=>2*π^2*((1-exp (-2*s))/s)^3) (𝓝[>]0) (𝓝 (2*π^2*(2:ℝ)^3)):=
    (center_short_ratio.pow 3).const_mul _
  have e:=a.div b (by positivity:2*π^2*(2:ℝ)^3≠0)
  have E:2/(2*π^2*(2:ℝ)^3)=1/(8*π^2):=by ring
  rw [E] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have sp:0<s:=hs
  change exp (-Δ*s)*(Δ-1+(3-Δ)*exp (-2*s))/(2*π^2*((1-exp (-2*s))/s)^3)=
    (L*s)^3*centerModeSum L Δ s
  rw [actual_center_sum lp hp sp]
  have z:0<1-exp (-2*s):=sub_pos.2 (exp_lt_one_iff.mpr (by linarith : -2*s<0))
  field_simp [lp.ne',sp.ne',z.ne',pi_ne_zero]
  <;>ring

abbrev FlatFive:=EuclideanSpace ℝ (Fin 5)
abbrev FlatSphere:=Metric.sphere (0:FlatFive) 1
def flatSphereArea:Measure FlatSphere:=(MeasureTheory.volume:Measure FlatFive).toSphere
theorem actual_flatS4_area:flatSphereArea.real univ=8*π^2/3:=by
  rw [flatSphereArea,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_odd (show Module.finrank ℝ FlatFive=2*2+1 by simp) _ _]
  norm_num [FlatFive,Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity:0≤π^2*8/15)]
  ring

def flatRadial(A r:ℝ):ℝ:=A/r^3
theorem flat_radial_derivative (A:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (flatRadial A) (-3*A/r^4) r:=by
  have e:HasDerivAt (fun x:ℝ=>x^3) (3*r^2) r:=by
    simpa using hasDerivAt_pow 3 r
  have d:HasDerivAt (fun x:ℝ=>A/x^3) ((0*r^3-A*(3*r^2))/(r^3)^2) r:=
    (hasDerivAt_const r A).div e (pow_ne_zero _ rp.ne')
  apply d.congr_deriv
  field_simp [rp.ne']
  <;>ring

theorem independent_flat_unit_flux(A:ℝ){r:ℝ}(rp:0<r):
    -deriv (flatRadial A) r * r^4 * flatSphereArea.real univ=1 ↔ A=1/(8*π^2):=by
  rw [(flat_radial_derivative A rp).deriv,actual_flatS4_area]
  have e:-(-3*A/r^4)*r^4*(8*π^2/3)=A*(8*π^2):=by
    field_simp [rp.ne'] <;>ring
  rw [e]
  exact (eq_div_iff (by positivity:8*π^2≠0)).symm

#print axioms center_UV_normalization
#print axioms actual_flatS4_area
#print axioms independent_flat_unit_flux
end AdS5CFT4.Moduli.GlobalKG

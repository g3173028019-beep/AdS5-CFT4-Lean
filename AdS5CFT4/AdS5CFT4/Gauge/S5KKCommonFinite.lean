import AdS5CFT4.Gauge.S5KKCommonRational
import AdS5CFT4.Gauge.RP5KKRegulatorMath
/-! Same physical cutoff ε=4t, y=e^(−ε/2) as projected tower.
Actual divergence 249/(256ε²); independently obtain familiar
finite one-loop E_c=−3/16, hence a=c=−1/4 in supersymmetric g=0
cylinder scheme. This is the common *10d* energy computation,
distinct from earlier true sharp P regulated KK-level sum. -/
noncomputable section
namespace AdS5CFT4.Gauge.S5KKCommon
open Real Filter Set
open AdS5CFT4.Gauge.RP5KK (cutoff actual_cutoff_limit actual_cutoff_range regulator_finite)
open scoped Topology
theorem true_remainder_limit:
    Tendsto (fun t:ℝ=>remPoly (cutoff t)/denom (cutoff t)) (𝓝[>] 0) (𝓝 (-685/4096)):=by
  have A:Continuous remPoly:=by unfold remPoly;fun_prop
  have B:Continuous denom:=by unfold denom;fun_prop
  have C:ContinuousAt (fun y:ℝ=>remPoly y/denom y) 1:=
    A.continuousAt.div B.continuousAt (by norm_num [denom])
  have E:=C.tendsto.comp actual_cutoff_limit
  rw [remainder_at_one] at E
  exact E
def regulatedFinite(t:ℝ):ℝ:=totalEnergy (cutoff t)-pole/(4*t^2)
theorem actual_full_energy_finite:
    Tendsto regulatedFinite (𝓝[>] 0) (𝓝 (-3/16)):=by
  have A:=regulator_finite.const_mul pole
  have B:=A.add true_remainder_limit
  have E:pole*(-1/12)+(-685/4096:ℝ)= -3/16:=by norm_num [pole]
  rw [E] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  have C:=actual_cutoff_range ht
  have F:=energy_remainder C.1 C.2
  unfold regulatedFinite
  linear_combination -F
theorem one_loop_a_finite:
    Tendsto (fun t=>4/3*regulatedFinite t) (𝓝[>] 0) (𝓝 (-1/4)):=by
  have E:=actual_full_energy_finite.const_mul (4/3:ℝ)
  norm_num at E ⊢
  exact E
theorem finite_color_matching(N:ℕ):
    Tendsto (fun t=>(N:ℝ)^2/4+4/3*regulatedFinite t) (𝓝[>] 0) (𝓝 (((N:ℝ)^2-1)/4)):=by
  have E:=one_loop_a_finite.const_add ((N:ℝ)^2/4)
  have A:(N:ℝ)^2/4+(-1/4:ℝ)=((N:ℝ)^2-1)/4:=by ring
  rw [A] at E
  exact E
#print axioms actual_full_energy_finite
#print axioms one_loop_a_finite
#print axioms finite_color_matching
end AdS5CFT4.Gauge.S5KKCommon

import AdS5CFT4.Moduli.D3KKShockSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Short-range dimensional crossover for the exact coincident
angular Green series. With fixed nonextremal horizon and dimensionless
external proper scale r, the six-power singularity is that of eight
transverse dimensions, not that of the dimension-three zero mode. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Real Filter Set
open scoped Topology

def diagonalGreen(r:ℝ):ℝ:=total r/(4*π^4*r)

theorem short_ratio:Tendsto (fun r:ℝ=>(1-exp (-r))/r) (𝓝[>]0) (𝓝 1):=by
  have d:HasDerivAt (fun r:ℝ=>1-exp (-r)) 1 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).neg.exp.const_sub 1)
  have z:=d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have e:slope (fun r:ℝ=>1-exp (-r)) 0=(fun r:ℝ=>(1-exp (-r))/r):=by
    funext r; simp [slope_def_field]
  rw [e] at z
  exact z

theorem weighted_short(a:ℝ):Tendsto (fun r:ℝ=>r^5*(exp (-a*r)*geo (exp (-r))))
    (𝓝[>]0) (𝓝 2):=by
  have C:Continuous (fun r:ℝ=>exp (-a*r)*(1+exp (-r))):=by fun_prop
  have A:Tendsto (fun r:ℝ=>exp (-a*r)*(1+exp (-r))) (𝓝[>]0) (𝓝 2):=by
    convert (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) using 1
    norm_num
  have B:=short_ratio.pow 5
  have D:=A.div B (by norm_num)
  have E:(2:ℝ)/(1:ℝ)^5=2:=by norm_num
  rw [E] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp:0<r:=hr
  have p:0<1-exp (-r):=sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  change exp (-a*r)*(1+exp (-r))/(((1-exp (-r))/r)^5)=r^5*(exp (-a*r)*geo (exp (-r)))
  unfold geo
  field_simp [rp.ne',p.ne'] <;> ring

theorem short_total:Tendsto (fun r:ℝ=>r^5*total r) (𝓝[>]0) (𝓝 2):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (weighted_short 3) (weighted_short 2)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_le_mul_of_nonneg_left (total_sandwich (show 0<r from hr)).1 (pow_nonneg (show 0≤r from (show 0<r from hr).le) 5)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_le_mul_of_nonneg_left (total_sandwich (show 0<r from hr)).2 (pow_nonneg (show 0≤r from (show 0<r from hr).le) 5)

theorem short_green:Tendsto (fun r:ℝ=>r^6*diagonalGreen r) (𝓝[>]0) (𝓝 (1/(2*π^4))):=by
  have A:=short_total.div_const (4*π^4)
  rw [show (2:ℝ)/(4*π^4)=1/(2*π^4) by ring] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  unfold diagonalGreen
  have rp:0<r:=hr
  field_simp [rp.ne',pi_ne_zero] <;>ring

#print axioms short_ratio
#print axioms short_total
#print axioms short_green
end AdS5CFT4.Moduli.KKShock

import AdS5CFT4.Moduli.SU2MonopoleProfiles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
/-! Actual PS endpoint behaviour: no artificial source at r=0
is assumed in the finite radial-energy computation. This proves
the limits needed by the Bogomolny boundary term, not the full
smooth extension of all Cartesian derivatives through the origin. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Filter Set Asymptotics
open scoped Topology

theorem exp_sinh_scaled_pos {z:ℝ}(zp:0<z):
    2*exp (-z)*sinh z=1-exp (-2*z) :=by
  have e:exp (-z)*exp z=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  have e2:exp (-z)*exp (-z)=exp (-2*z):=by rw [←exp_add];congr 1;ring
  rw [sinh_eq,←e2]
  linear_combination e
theorem exp_cosh_scaled(z:ℝ):
    2*exp (-z)*cosh z=1+exp (-2*z):=by
  have e:exp (-z)*exp z=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  have e2:exp (-z)*exp (-z)=exp (-2*z):=by rw [←exp_add];congr 1;ring
  rw [cosh_eq,←e2]
  linear_combination e

theorem base_K_limit:Tendsto (fun z:ℝ=>z/sinh z) atTop (𝓝 0):=by
  have a:Tendsto (fun z:ℝ=>z*exp (-z)) atTop (𝓝 0):=by
    simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have b:Tendsto (fun z:ℝ=>exp (-2*z)) atTop (𝓝 0):=
    by simpa only [Function.comp_def,neg_mul,id_eq] using tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have L:= (a.const_mul 2).div (b.const_sub 1) (by norm_num : (1-0:ℝ)≠0)
  have L':Tendsto (fun z:ℝ=>2*(z*exp (-z))/(1-exp (-2*z))) atTop (𝓝 0):=by
    change Tendsto (fun z:ℝ=>2*(z*exp (-z))/(1-exp (-2*z))) atTop (𝓝 (2*0/(1-0))) at L
    simpa using L
  apply L'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [←exp_sinh_scaled_pos hz]
  field_simp [(exp_pos (-z)).ne',(sinh_pos_iff.mpr hz).ne']

theorem base_ratio_limit:Tendsto (fun z:ℝ=>cosh z/sinh z) atTop (𝓝 1):=by
  have b:Tendsto (fun z:ℝ=>exp (-2*z)) atTop (𝓝 0):=
    by simpa only [Function.comp_def,neg_mul,id_eq] using tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have L:=(b.const_add 1).div (b.const_sub 1) (by norm_num : (1-0:ℝ)≠0)
  have L':Tendsto (fun z:ℝ=>(1+exp (-2*z))/(1-exp (-2*z))) atTop (𝓝 1):=by
    change Tendsto (fun z:ℝ=>(1+exp (-2*z))/(1-exp (-2*z))) atTop (𝓝 ((1+0)/(1-0))) at L
    simpa using L
  apply L'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [←exp_cosh_scaled,←exp_sinh_scaled_pos hz]
  field_simp [(exp_pos (-z)).ne',(sinh_pos_iff.mpr hz).ne']

theorem PSK_infty {v:ℝ}(vp:0<v):Tendsto (PSK v) atTop (𝓝 0):=
  base_K_limit.comp (tendsto_id.const_mul_atTop vp)
theorem PSH_infty {v:ℝ}(vp:0<v):Tendsto (PSH v) atTop (𝓝 v):=by
  have a:= (base_ratio_limit.comp (tendsto_id.const_mul_atTop vp)).const_mul v
  have b:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by
    simpa only [one_div] using (tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0))
  have e:PSH v=fun r=>v*(cosh (v*r)/sinh (v*r))-1/r:=by funext r;unfold PSH;ring
  rw [e];simpa only [mul_one,sub_zero,Function.comp_def,id_eq] using a.sub b

theorem base_K_zero:Tendsto (fun z:ℝ=>z/sinh z) (𝓝[>]0) (𝓝 1):=by
  have nz:∀ᶠ z:ℝ in 𝓝[>]0,sinh z≠0:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (sinh_pos_iff.mpr hz).ne'
  have h: id ~[𝓝[>] (0:ℝ)] sinh:=Real.isEquivalent_sinh.symm.mono nhdsWithin_le_nhds
  have l:=(isEquivalent_iff_tendsto_one nz).mp h
  change Tendsto (fun z:ℝ=>z/sinh z) (𝓝[>]0) (𝓝 1) at l
  exact l

theorem PSK_zero {v:ℝ}(vp:0<v):Tendsto (PSK v) (𝓝[>]0) (𝓝 1):=by
  have q:Tendsto (fun r:ℝ=>v*r) (𝓝[>]0) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have c:Continuous (fun r:ℝ=>v*r):=by fun_prop
      simpa using c.continuousAt (x:=0).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos vp hr
  exact base_K_zero.comp q

theorem PSH_monotone {v:ℝ}(vp:0<v):MonotoneOn (PSH v) (Ioi 0):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro r hr;exact (PSH_jet vp hr).continuousAt.continuousWithinAt
  · intro r hr;exact (PSH_jet vp (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have rp:0<r:=interior_subset hr
    rw [(PSH_jet vp rp).deriv]
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (PSK_pos vp rp).le (PSK_le_one vp rp))) (sq_nonneg _)
theorem PSH_le {v r:ℝ}(vp:0<v)(rp:0<r):PSH v r≤v:=by
  apply ge_of_tendsto (PSH_infty vp)
  filter_upwards [eventually_ge_atTop r] with R hR
  exact (PSH_monotone vp) rp (rp.trans_le hR) hR

def PSBoundary(v r:ℝ):ℝ:=PSH v r*(1-(PSK v r)^2)
theorem PSBoundary_infty {v:ℝ}(vp:0<v):Tendsto (PSBoundary v) atTop (𝓝 v):=by
  change Tendsto (fun r=>PSH v r*(1-PSK v r^2)) atTop (𝓝 v)
  simpa using (PSH_infty vp).mul ((PSK_infty vp).pow 2 |>.const_sub 1)
theorem PSBoundary_zero {v:ℝ}(vp:0<v):Tendsto (PSBoundary v) (𝓝[>]0) (𝓝 0):=by
  have L:Tendsto (fun r=>v*(1-(PSK v r)^2)) (𝓝[>]0) (𝓝 0):=by
    simpa using (((PSK_zero vp).pow 2).const_sub 1).const_mul v
  apply squeeze_zero' _ _ L
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (PSH_nonneg vp hr) (sub_nonneg.mpr (pow_le_one₀ (PSK_pos vp hr).le (PSK_le_one vp hr)))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_le_mul_of_nonneg_right (PSH_le vp hr) (sub_nonneg.mpr (pow_le_one₀ (PSK_pos vp hr).le (PSK_le_one vp hr)))
#print axioms PSK_zero
#print axioms PSH_infty
#print axioms PSBoundary_zero
end AdS5CFT4.Moduli.SU2Monopole

import AdS5CFT4.Gauge.ROpticalAC

/-! # Independent ultraviolet and infrared checks on the all-frequency measurement
The high-frequency ratio is fixed by the same R-current C_J measured from
the vacuum Maxwell Dirichlet kernel: Re σ/ω→π³ C_J/12. When calibrated
to the unit SO(2) charge free-field Wick C_J, this is dim(g)/(16π). -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Real Filter Set
open scoped Topology

def ratio (t:ℝ):=sinh t/(cosh t-cos t)
theorem ratio_image {t:ℝ} (p:0<t):
    ratio t=(1-exp (-t)^2)/(1-2*exp (-t)*cos t+exp (-t)^2):=by
  let r:=exp (-t)
  have inv:r*exp t=1:=by rw [←exp_add];simp
  have num:1-r^2=2*r*sinh t:=by rw [sinh_eq];change 1-r^2=2*r*((exp t-r)/2);linear_combination -inv
  have den:1-2*r*cos t+r^2=2*r*(cosh t-cos t):=by rw [cosh_eq];change _=2*r*((exp t+r)/2-cos t);linear_combination -inv
  have h:cosh t-cos t≠0:=sub_ne_zero.mpr (ne_of_gt ((cos_le_one _).trans_lt (one_lt_cosh.mpr p.ne')))
  change ratio t=(1-r^2)/(1-2*r*cos t+r^2);rw [num,den];unfold ratio
  field_simp [show r≠0 from (exp_pos _).ne',h]

theorem ratio_uv:Tendsto ratio atTop (𝓝 1):=by
  let R:=fun t:ℝ=>exp (-t)
  have E:Tendsto R atTop (𝓝 0):=tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have EC:Tendsto (fun t:ℝ=>R t*cos t) atTop (𝓝 0):=by
    refine squeeze_zero_norm' ?_ E
    filter_upwards with t;simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<R t from exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have n:=(tendsto_const_nhds (x:=(1:ℝ))).sub (E.pow 2)
  have d:=((tendsto_const_nhds (x:=(1:ℝ))).sub (EC.const_mul 2)).add (E.pow 2)
  have q:=n.div d (by norm_num)
  norm_num at q;apply q.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [ratio_image ht];change (1-R t^2)/(1-2*(R t*cos t)+R t^2)=_;dsimp[R];ring

theorem ultraviolet_against_current {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2):
    Tendsto (fun w=>opticalConductivity L H g2 w/omega L H w) atTop (𝓝 (π^3/12*((6/π^2)/(g2/L)))):=by
  have U:Tendsto (fun w:ℝ=>π*w) atTop atTop:=tendsto_id.const_mul_atTop pi_pos
  have t:=(ratio_uv.comp U).const_mul (π*L/(2*g2))
  rw [mul_one] at t
  rw [←show π*L/(2*g2)=π^3/12*((6/π^2)/(g2/L)) by field_simp [pi_ne_zero,hL.ne',hg.ne'];ring]
  apply t.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with w pw
  change (π*L/(2*g2))*ratio (π*w)=_
  unfold opticalConductivity spectralShape omega RCurrent.sigmaDC ratio
  field_simp [hL.ne',hH.ne',hg.ne',pw.ne'] <;> ring

theorem infrared_DC (L H g2:ℝ):
    Tendsto (opticalConductivity L H g2) (𝓝[≠] 0) (𝓝 (RCurrent.sigmaDC L H g2)):=by
  unfold opticalConductivity;simpa only [mul_one] using infrared_shape.const_mul (RCurrent.sigmaDC L H g2)
#print axioms ultraviolet_against_current
#print axioms infrared_DC
end AdS5CFT4.Gauge.ROptics.Source

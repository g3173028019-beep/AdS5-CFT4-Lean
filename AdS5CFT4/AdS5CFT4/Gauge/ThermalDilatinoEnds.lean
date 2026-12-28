import AdS5CFT4.Gauge.ThermalDilatinoProfile
/-! Actual radial endpoint coefficients. For mL=3/2 source weight
z^{3/2}, response weight z^{−3/2}, z=L²/r. At the Lorentzian
horizon the difference of plus/minus modes is O(√f) with an
explicit finite quotient. This is the cancellation needed by
the independently computed singular-to-regular spin boost. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Real Filter Set
open AdS5CFT4.Moduli.Black (lapse)
open scoped Topology

def basePow(t:ℝ):ℝ:=fourth t^3
def baseInvPow(t:ℝ):ℝ:=(basePow t)⁻¹
theorem basePow_jet :HasDerivAt basePow (3/4) 1:=by
  have E:=fourth_jet (by norm_num : (0:ℝ)<1) rfl (hasDerivAt_id' (1:ℝ))
  convert E.pow 3 using 1
  · funext t;rfl
  · norm_num [fourth]
theorem baseInvPow_jet:HasDerivAt baseInvPow (-3/4) 1:=by
  have A:basePow 1=1:=by norm_num [basePow,fourth]
  convert basePow_jet.inv (by simp [A]) using 1
  · funext t;rfl
  · norm_num [A]

theorem base_Hlimit {H:ℝ}(hh:0<H):
    Tendsto (base H) (𝓝[>] H) (𝓝[>] (1:ℝ)):=by
  have C:Continuous (base H):=by unfold base disc;fun_prop
  have E:base H H=1:=(horizon_values hh).1
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · rw [←E];exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr:H<r)
    change 1<base H r
    unfold base
    apply (lt_div_iff₀ (sq_pos_of_pos hh)).mpr
    have A:H^2<r^2:=pow_lt_pow_left₀ hr hh.le (by decide :2≠0)
    nlinarith [Real.sqrt_nonneg (disc H r)]

theorem diff_base_limit:
    Tendsto (fun t=>(basePow t-baseInvPow t)/(t-1)) (𝓝[>] (1:ℝ)) (𝓝 (3/2)):=by
  have E:HasDerivAt (fun t=>basePow t-baseInvPow t) (3/2) 1:=by
    convert basePow_jet.sub baseInvPow_jet using 1
    norm_num
  have A:basePow 1-baseInvPow 1=0:=by norm_num [basePow,baseInvPow,fourth]
  have T:=E.tendsto_slope
  apply (T.mono_left (nhdsWithin_mono _ (show Ioi (1:ℝ)⊆({1}:Set ℝ)ᶜ from fun x h=>(show 1<x from h).ne'))).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:1<t)
  rw [slope_def_field,A,sub_zero]

theorem base_lapse_ratio {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    (base H r-1)/Real.sqrt (lapse L H r)=
      L*r/H^2*(1+Real.sqrt (disc H r)/(r^2+H^2)):=by
  have rp:=hh.trans hr
  have S:0<Real.sqrt (disc H r):=Real.sqrt_pos.mpr (disc_pos hh hr)
  have D:0<r^2+H^2:=by positivity
  have E:Real.sqrt (disc H r)^2=disc H r:=Real.sq_sqrt (disc_pos hh hr).le
  rw [sqrt_lapse_formula hl hh hr]
  unfold base
  field_simp [hl.ne',hh.ne',rp.ne',S.ne',D.ne']
  unfold disc at E ⊢
  nlinarith only [E]

theorem horizon_difference {L H:ℝ}(hl:0<L)(hh:0<H):
    Tendsto (fun r=>(plus H r-minus H r)/Real.sqrt (lapse L H r))
      (𝓝[>] H) (𝓝 ((3/2)*L/H)):=by
  have T:=diff_base_limit.comp (base_Hlimit hh)
  have C:ContinuousAt (fun r=>L*r/H^2*(1+Real.sqrt (disc H r)/(r^2+H^2))) H:=by
    unfold disc;fun_prop (disch:=positivity)
  have A:Tendsto (fun r=>L*r/H^2*(1+Real.sqrt (disc H r)/(r^2+H^2))) (𝓝[>] H) (𝓝 (L/H)):=by
    have E:L*H/H^2*(1+Real.sqrt (disc H H)/(H^2+H^2))=L/H:=by
      norm_num [disc];field_simp [hh.ne']
    rw [←E]
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  have U:=T.mul A
  rw [show (3/2:ℝ)*(L/H)=(3/2)*L/H by ring] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:H<r)
  have B:1<base H r:=by
    unfold base;apply (lt_div_iff₀ (sq_pos_of_pos hh)).mpr
    have D:H^2<r^2:=pow_lt_pow_left₀ hr hh.le (by decide :2≠0)
    nlinarith [Real.sqrt_nonneg (disc H r)]
  rw [←base_lapse_ratio hl hh hr]
  change (plus H r-minus H r)/(base H r-1)*((base H r-1)/Real.sqrt (lapse L H r))=_
  field_simp [(sub_pos.mpr B).ne',(Real.sqrt_pos.mpr (exterior_positive hl hh hr)).ne'] <;>ring

def uvWeight(L r:ℝ):ℝ:=(Real.sqrt (L^2/r))^3

theorem compact_base {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    base H r*(L^2/r)^2=L^4/H^2*(1+Real.sqrt (1-(H/r)^4)):=by
  have rp:=hh.trans hr
  have A:disc H r=r^4*(1-(H/r)^4):=by
    unfold disc;field_simp [rp.ne'] <;>ring
  have B:Real.sqrt (disc H r)=r^2*Real.sqrt (1-(H/r)^4):=by
    rw [A,Real.sqrt_mul (pow_nonneg rp.le _),show r^4=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  unfold base
  rw [B]
  field_simp [hl.ne',hh.ne',rp.ne'] <;>ring

theorem weight_source {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r):
    uvWeight L r*plus H r=
      basePow (L^4/H^2*(1+Real.sqrt (1-(H/r)^4))):=by
  have rp:=hh.trans hr
  have Z:0<L^2/r:=by positivity
  rw [←compact_base hl hh hr]
  unfold uvWeight plus basePow fourth
  rw [Real.sqrt_mul (base_pos hh hr.le).le,Real.sqrt_sq Z.le,
    Real.sqrt_mul (Real.sqrt_nonneg _),mul_pow]
  ring

def sourceCoefficient(L H:ℝ):ℝ:=basePow (2*L^4/H^2)

theorem true_UV_source {L H:ℝ}(hl:0<L)(hh:0<H):
    Tendsto (fun r=>uvWeight L r*plus H r) atTop (𝓝 (sourceCoefficient L H)):=by
  have U:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have C:Continuous (fun u:ℝ=>basePow (L^4/H^2*(1+Real.sqrt (1-u^4)))):=by unfold basePow fourth;fun_prop
  have T:=C.continuousAt.tendsto.comp U
  have A:basePow (L^4/H^2*(1+Real.sqrt (1-(0:ℝ)^4)))=sourceCoefficient L H:=by
    unfold sourceCoefficient;congr 1;norm_num;ring
  rw [A] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  exact (weight_source hl hh hr).symm

theorem source_pos {L H:ℝ}(hl:0<L)(hh:0<H):0<sourceCoefficient L H:=by
  unfold sourceCoefficient basePow fourth
  positivity
theorem true_UV_response {L H:ℝ}(hl:0<L)(hh:0<H):
    Tendsto (fun r=>minus H r/uvWeight L r) atTop (𝓝 ((sourceCoefficient L H)⁻¹)):=by
  have T:=(true_UV_source hl hh).inv₀ (source_pos hl hh).ne'
  apply T.congr'
  filter_upwards with r
  unfold minus
  rw [mul_inv_rev,div_eq_mul_inv]
#print axioms base_Hlimit
#print axioms horizon_difference
#print axioms true_UV_source
#print axioms true_UV_response
end AdS5CFT4.Gauge.ThermalDilatino

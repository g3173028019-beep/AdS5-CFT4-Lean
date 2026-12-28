import AdS5CFT4.Moduli.LLMFluxRingCharge

/-! Independent RR cycle of the central white hole of a black
annulus. It uses the *untilded* three-sphere and magnetic scalar
B_t=−y²e^{2G}/4, not the black band's tilded RR component. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval

def electricGauge(a b r y:ℝ):ℝ:=magneticBt y (-(ringZ a b r y))*ringV a b r y
def holePolar(a b y r:ℝ):ℝ:=deriv (fun s↦electricGauge a b s y) r-
  r/4*y^3*deriv (fun s↦(ringZ a b r s+1/2)/s^2) y
def holeFivePeriod(gs a b y:ℝ):ℝ:= (4/gs)*(∫_:ℝ in 0..2*π,(1:ℝ))*
  Global.area3.real univ*(∫r in 0..a,holePolar a b y r)

theorem other_den {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y)(r:ℝ):0<1-2*ringZ a b r y:=by
  have mono:StrictMonoOn (fun s↦1/2-diskZ s r y) (Ioi 0):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · intro s _;exact (ring_primitives hy s r).1.continuousAt.continuousWithinAt
    · intro s hs;rw [isOpen_Ioi.interior_eq] at hs;change 0<s at hs
      rw [(ring_primitives hy s r).1.deriv];unfold shellZ A;positivity [(discriminant hy s r).1]
  have ord:=mono ha (ha.trans ab) ab;unfold ringZ;linarith

theorem hole_gauge_smooth {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y):
    ContDiff ℝ 1 (fun r↦electricGauge a b r y):=by
  obtain ⟨za,va⟩:=radial_fields_smooth ha hy
  obtain ⟨zb,vb⟩:=radial_fields_smooth (ha.trans ab) hy
  have zr:ContDiff ℝ 1 (fun r↦ringZ a b r y):=by unfold ringZ;fun_prop
  have den:∀r,1+2*(-ringZ a b r y)≠0:=by intro r;have:=other_den ha ab hy r;linarith
  unfold electricGauge magneticBt ringV;fun_prop (disch:=assumption)

theorem hole_source_jet {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y)(r:ℝ):
    HasDerivAt (fun s↦(ringZ a b r s+1/2)/s^2) ((chargeSource a b r y-2)/y^3) y:=by
  have z':HasDerivAt (ringZ a b r) (dyZ b r y-dyZ a r y) y:=
    ((height_jet (ha.trans ab) hy r).const_add (1/2:ℝ)).sub (height_jet ha hy r)
  apply ((z'.add_const (1/2:ℝ)).div ((hasDerivAt_id y).fun_pow 2) (pow_ne_zero _ hy.ne')).congr_deriv
  dsimp;unfold chargeSource ringSlope slope;field_simp <;>ring

theorem hollow_source {a b r:ℝ}(ha:0<a)(ab:a<b)(hr:0≤r)(ra:r<a):
    Tendsto (fun y↦2-chargeSource a b r y) (𝓝[>] 0) (𝓝 2):=by
  have za:=disk_boundary ha hr ra.ne
  have zb:=disk_boundary (ha.trans ab) hr (ra.trans ab).ne
  rw [if_pos ra] at za;rw [if_pos (ra.trans ab)] at zb
  have sa:=(slope_off ha hr ra.ne).1
  have sb:=(slope_off (ha.trans ab) hr (ra.trans ab).ne).1
  have ans:=((sb.sub sa).sub (((zb.const_add (1/2:ℝ)).sub za|>.sub_const (1/2:ℝ)).const_mul 2)).const_sub 2
  unfold chargeSource ringSlope ringZ
  simpa only [show (2:ℝ)-(0-0-2*(1/2+-(1/2)- -(1/2)-1/2))=2 by norm_num] using ans

theorem axis_vanish {a b y:ℝ}(hy:0<y):electricGauge a b 0 y=0:=by
  have v(R:ℝ):diskV R 0 y=0:=by
    have d:disc R 0 y=y^2+R^2:=by
      unfold disc B;rw [show ((0:ℝ)^2+y^2-R^2)^2+4*y^2*R^2=(y^2+R^2)^2 by ring,sqrt_sq (by positivity)]
    simp only [diskV,d,A,zero_pow (by decide:2≠0),zero_add,div_self (by positivity:y^2+R^2≠0),sub_self,zero_div]
  simp [electricGauge,ringV,v]

theorem hole_edge {a b:ℝ}(ha:0<a)(ab:a<b):
    Tendsto (electricGauge a b a) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y↦spherePlus y (ringZ a b a y)) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨⟨hz,hv⟩,_⟩:=edges ha ab
  have hh:Tendsto (fun y:ℝ↦y) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have rat:=((hz.const_mul 2).const_add (1:ℝ)).div ((hz.const_mul 2).const_sub (1:ℝ)) (by norm_num)
  constructor
  · have t:=(((hh.mul hv).mul rat).div_const 4).neg
    convert t using 1 <;> first | (funext y;unfold electricGauge magneticBt;simp only [Pi.div_apply];ring) |norm_num
  · simpa [spherePlus] using hh.mul (Real.continuous_sqrt.continuousAt.tendsto.comp rat)

theorem hole_height_flux {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y):
    (∫r in 0..a,holePolar a b y r)=electricGauge a b a y+
    (∫r in 0..a,r*(2-chargeSource a b r y))/4:=by
  let p:ℝ→ℝ:=fun s↦electricGauge a b s y
  have sm:ContDiff ℝ 1 p:=hole_gauge_smooth ha ab hy
  have dp:Continuous (deriv p):=sm.continuous_deriv (by norm_num)
  have cc:=radial_source_continuous ha ab hy
  have ci:Continuous (fun r↦(r*(2-chargeSource a b r y))/4):=by fun_prop
  have point(r:ℝ):holePolar a b y r=deriv p r+(r*(2-chargeSource a b r y))/4:=by
    rw [holePolar,(hole_source_jet ha ab hy r).deriv];change deriv p r-_=_;field_simp <;>ring
  simp_rw [point];rw [intervalIntegral.integral_add (dp.intervalIntegrable _ _) (ci.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub (fun x _↦(sm.differentiable (by norm_num)).differentiableAt) (dp.intervalIntegrable _ _)]
  simp_rw [div_eq_mul_inv];rw [intervalIntegral.integral_mul_const];dsimp [p];rw [axis_vanish hy];ring

theorem hole_source_limit {a b:ℝ}(ha:0<a)(ab:a<b):
    Tendsto (fun y↦∫r in 0..a,r*(2-chargeSource a b r y)) (𝓝[>] 0) (𝓝 (a^2)):=by
  have c:(∫r in 0..a,r*2)=a^2:=by rw [intervalIntegral.integral_mul_const,integral_id];ring
  rw [←c];apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _↦5*a)
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    have cc:=radial_source_continuous ha ab hy
    exact (show Continuous (fun r↦r*(2-chargeSource a b r y)) by fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    filter_upwards with r;intro hr;rw [uIoc_of_le ha.le] at hr
    have rp:0<r:=hr.1
    have src:=abs_le.mp (source_bound ha ab hy r)
    have bound:|2-chargeSource a b r y|≤5:=by apply abs_le.mpr;constructor <;>linarith
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos rp]
    calc
      _≤r*5:=mul_le_mul_of_nonneg_left bound rp.le
      _≤5*a:=by linarith [hr.2]
  · exact intervalIntegrable_const
  · filter_upwards [volume.ae_ne a] with r ne;intro hr;rw [uIoc_of_le ha.le] at hr
    exact (hollow_source ha ab hr.1.le (lt_of_le_of_ne hr.2 ne)).const_mul r

theorem hole_period {a b:ℝ}(ha:0<a)(ab:a<b)(gs:ℝ):
    Tendsto (holeFivePeriod gs a b) (𝓝[>] 0) (𝓝 ((4*π^3/gs)*a^2)) ∧
    Tendsto (fun y↦spherePlus y (ringZ a b a y)) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨ed,sph⟩:=hole_edge ha ab
  refine ⟨?_,sph⟩
  have z:Tendsto (fun y↦∫r in 0..a,holePolar a b y r) (𝓝[>] 0) (𝓝 (a^2/4)):=by
    have h:=ed.add ((hole_source_limit ha ab).div_const 4)
    rw [zero_add] at h;apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (hole_height_flux ha ab hy).symm
  unfold holeFivePeriod;rw [Global.unit3_area];simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  convert z.const_mul (4/gs*(2*π)*(2*π^2)) using 1;congr 1;ring
#print axioms hole_source_jet
#print axioms hole_period
end AdS5CFT4.Moduli.LLM.Flux

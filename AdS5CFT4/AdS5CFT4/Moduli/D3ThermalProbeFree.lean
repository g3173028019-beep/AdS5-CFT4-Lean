import AdS5CFT4.Moduli.D3ThermalProbeGeometry
/-! Exact force and free-energy profile of a planar parallel D3 probe
outside the classical black throat, with C4 horizon-zero gauge.
Rationalization controls both the small-gap and large-mass limits.
A finite proper-distance gradient is separated from the divergent
coordinate force at the horizon. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set
open scoped Topology
def w(H r:ℝ):ℝ:=sqrt (blackFactor H r)
theorem w_sq {H r:ℝ}(hp:0<H)(hr:H≤r):w H r^2=blackFactor H r:=
  sq_sqrt (factor_nonneg hp hr)
theorem w_pos {H r:ℝ}(hp:0<H)(hr:H<r):0<w H r:=sqrt_pos.mpr (factor_pos hp hr)
theorem w_nonneg(H r:ℝ):0≤w H r:=sqrt_nonneg _
theorem w_lt_one {H r:ℝ}(hp:0<H)(hr:H≤r):w H r<1:=by
  have p:0<(H/r)^4:=by positivity [show 0<r from hp.trans_le hr]
  have e:=w_sq hp hr
  unfold blackFactor at e
  nlinarith [w_nonneg H r]
theorem factor_jet {H r:ℝ}(rp:0<r):
    HasDerivAt (blackFactor H) (4*H^4/r^5) r:=by
  have e:blackFactor H=(fun t=>1-H^4/t^4):=by funext t;unfold blackFactor;rw [div_pow]
  rw [e]
  apply (((hasDerivAt_const r (H^4)).div (hasDerivAt_pow 4 r) (pow_ne_zero _ rp.ne')).const_sub 1).congr_deriv
  field_simp [rp.ne'];ring
theorem w_jet {H r:ℝ}(hp:0<H)(hr:H<r):
    HasDerivAt (w H) (2*H^4/(r^5*w H r)) r:=by
  apply ((factor_jet (hp.trans hr)).sqrt (factor_pos hp hr).ne').congr_deriv
  unfold w
  field_simp [(w_pos hp hr).ne'];ring

def cost(T3 L H:ℝ):ℝ:=T3*H^4/(2*L^4)
def renFree(T3 L H r:ℝ):ℝ:=staticFree T3 L H r-cost T3 L H
theorem rational_free {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H≤r)(T3:ℝ):
    staticFree T3 L H r=T3*H^4/L^4*(w H r/(1+w H r)):=by
  have rp:=hp.trans_le hr
  have q:=w_sq hp hr
  have h4:H^4=r^4*(1-w H r^2):=by
    unfold blackFactor at q
    field_simp [rp.ne'] at q
    linarith
  have z:0<1+w H r:=by positivity [w_nonneg H r]
  rw [actual_static_free lp hp hr]
  change _*(r^4*w H r-(r^4-H^4))=_
  rw [h4]
  field_simp [lp.ne',z.ne'];ring
theorem rational_renFree {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H≤r)(T3:ℝ):
    renFree T3 L H r= -T3*H^8/(2*L^4*r^4*(1+w H r)^2):=by
  have rp:=hp.trans_le hr
  have q:=w_sq hp hr
  have h4:H^4=r^4*(1-w H r^2):=by
    unfold blackFactor at q
    field_simp [rp.ne'] at q
    linarith
  have z:0<1+w H r:=by positivity [w_nonneg H r]
  unfold renFree cost
  rw [rational_free lp hp hr,show H^8=(H^4)^2 by ring,h4]
  field_simp [lp.ne',rp.ne',z.ne'];ring

theorem free_horizon {L H:ℝ}(lp:0<L)(hp:0<H)(T3:ℝ):
    staticFree T3 L H H=0:=by rw [actual_static_free lp hp le_rfl];simp [blackFactor,hp.ne']
theorem free_between {L H r T3:ℝ}(lp:0<L)(hp:0<H)(tp:0<T3)(hr:H<r):
    0<staticFree T3 L H r∧staticFree T3 L H r<cost T3 L H:=by
  rw [rational_free lp hp hr.le]
  constructor
  · positivity [w_pos hp hr]
  · unfold cost
    have z:0<1+w H r:=by positivity [w_nonneg H r]
    have p:0<T3*H^4/L^4:=by positivity
    have ee:w H r/(1+w H r)<1/2:=(div_lt_iff₀ z).mpr (by linarith [w_lt_one hp hr.le])
    calc _< T3*H^4/L^4*(1/2):=mul_lt_mul_of_pos_left ee p
      _=_:=by ring

theorem actual_gradient {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(T3:ℝ):
    HasDerivAt (staticFree T3 L H) (2*T3*H^8/(L^4*r^5*w H r*(1+w H r)^2)) r:=by
  have z:0<1+w H r:=by positivity [w_nonneg H r]
  have eq:staticFree T3 L H=ᶠ[𝓝 r] (fun u=>T3*H^4/L^4*(w H u/(1+w H u))):=by
    filter_upwards [lt_mem_nhds hr] with u hu
    exact rational_free lp hp hu.le T3
  have j:=(((w_jet hp hr).div ((w_jet hp hr).const_add 1) z.ne').const_mul (T3*H^4/L^4))
  apply (j.congr_of_eventuallyEq eq).congr_deriv
  field_simp [lp.ne',(hp.trans hr).ne',(w_pos hp hr).ne',z.ne'];ring

theorem physical_inward_force {L H r T3:ℝ}(lp:0<L)(hp:0<H)(tp:0<T3)(hr:H<r):
    -deriv (staticFree T3 L H) r<0:=by
  rw [(actual_gradient lp hp hr T3).deriv]
  have p:0<2*T3*H^8/(L^4*r^5*w H r*(1+w H r)^2):=by
    positivity [hp.trans hr,w_pos hp hr]
  linarith
theorem literal_strict_lifting {L H T3:ℝ}(lp:0<L)(hp:0<H)(tp:0<T3):
    StrictMonoOn (staticFree T3 L H) (Ioi H):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi H)
  · intro r hr;exact (actual_gradient lp hp hr T3).continuousAt.continuousWithinAt
  · intro r hr
    have h:H<r:=interior_subset hr
    rw [(actual_gradient lp hp h T3).deriv]
    positivity [hp.trans h,w_pos hp h]

theorem w_UV(H:ℝ):Tendsto (w H) atTop (𝓝 1):=by
  have h:Tendsto (fun u:ℝ=>H/u) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  change Tendsto (fun u=>sqrt (1-(H/u)^4)) atTop _
  simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (h.pow 4)).sqrt
theorem free_UV {L H:ℝ}(lp:0<L)(hp:0<H)(T3:ℝ):
    Tendsto (staticFree T3 L H) atTop (𝓝 (cost T3 L H)):=by
  have c:ContinuousAt (fun w:ℝ=>T3*H^4/L^4*(w/(1+w))) 1:=by fun_prop (disch:=norm_num)
  have j:=c.tendsto.comp (w_UV H)
  have e:T3*H^4/L^4*(1/(1+1))=cost T3 L H:=by unfold cost;ring
  rw [e] at j
  apply j.congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  exact (rational_free lp hp hr.le _).symm
theorem actual_UV_tail {L H:ℝ}(lp:0<L)(hp:0<H)(T3:ℝ):
    Tendsto (fun r=>r^4*renFree T3 L H r) atTop (𝓝 (-T3*H^8/(8*L^4))) :=by
  have c:ContinuousAt (fun w:ℝ=>-T3*H^8/(2*L^4*(1+w)^2)) 1:=by
    fun_prop (disch:=positivity)
  have j:=c.tendsto.comp (w_UV H)
  have e: -T3*H^8/(2*L^4*(1+1)^2)= -T3*H^8/(8*L^4):=by ring
  rw [e] at j
  apply j.congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  rw [rational_renFree lp hp hr.le]
  simp only [Function.comp_apply]
  field_simp [(hp.trans hr).ne']

def properGradient(T3 L H r:ℝ):ℝ:=
  sqrt (Black.lapse L H r)*deriv (staticFree T3 L H) r
theorem proper_gradient {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(T3:ℝ):
    properGradient T3 L H r=2*T3*H^8/(L^5*r^4*(1+w H r)^2):=by
  unfold properGradient
  rw [(actual_gradient lp hp hr T3).deriv,factor_eq lp (hp.trans hr),
    sqrt_mul (sq_nonneg _),sqrt_sq (div_nonneg (hp.trans hr).le lp.le)]
  change r/L*w H r * _=_
  field_simp [lp.ne',(hp.trans hr).ne',(w_pos hp hr).ne']
theorem proper_gradient_horizon {L H:ℝ}(lp:0<L)(hp:0<H)(T3:ℝ):
    Tendsto (properGradient T3 L H) (𝓝[>]H) (𝓝 (2*T3*H^4/L^5)):=by
  have c:ContinuousAt (fun r=>2*T3*H^8/(L^5*r^4*(1+w H r)^2)) H:=by
    unfold w blackFactor
    fun_prop (disch:=first | exact hp.ne' | positivity)
  have e:2*T3*H^8/(L^5*H^4*(1+w H H)^2)=2*T3*H^4/L^5:=by
    simp [w,blackFactor,hp.ne']
    field_simp [hp.ne']
  have j:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  rw [e] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (proper_gradient lp hp hr _).symm

#print axioms actual_UV_tail
#print axioms literal_strict_lifting
#print axioms proper_gradient_horizon
end AdS5CFT4.Moduli.ThermalProbe

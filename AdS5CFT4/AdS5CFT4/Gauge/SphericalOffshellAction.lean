import AdS5CFT4.Gauge.SphericalOffshellMeasure
import AdS5CFT4.Moduli.D3HawkingPage
/-! Genuine Einstein–Hilbert + outward Gibbons–Hawking action
of the smooth fixed-temperature off-shell family. Fundamental
theorem of calculus gives the exact endpoint flux, not
a conical entropy inserted by hand. Matched thermal AdS
subtraction uses the actual cutoff time-circle length. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Filter Set MeasureTheory
open AdS5CFT4.Moduli.Global (F mass FD FDD dF ddF EUaction finite_EU_action euclideanScalar Euclidean_scalar_on_shell
  thermal_pos redshift matched_circle cutoff_shift redshift_limit excessEnergy excess_energy_eq areaEntropy horizon_entropy)
open scoped Topology Interval
def pref(G β:ℝ):ℝ:=β*(2*Real.pi^2)/(8*Real.pi*G)
def rawAction(L G β h K c:ℝ):ℝ:=
   -(pref G β)/2*(∫u in h..c, rawDensity L h K u)-
     pref G β*(Real.sqrt (edgeGram (lapse L h K) c).det*
       traceK (lapse L h K) (F L (mass L h)) c)
theorem actual_fluxD_continuous {L h:ℝ}(lp:0<L)(hp:0<h)(K c:ℝ):
    ContinuousOn (fluxD L h K) (Icc h c):=by
  have A:ContinuousOn (fRad (c0 L h K) h) (Icc h c):=
    fun u hu=>(actual_factor_radial hp hu.1 _).continuousAt.continuousWithinAt
  have B:ContinuousOn (fD (c0 L h K) h) (Icc h c):=
    fun u hu=>(actual_factor_second hp hu.1 _).continuousAt.continuousWithinAt
  have C:ContinuousOn (fDD (c0 L h K) h) (Icc h c):=by
    intro u hu
    have P:=base_pos hp hu.1
    apply ContinuousAt.continuousWithinAt
    have B0:ContinuousAt (base h) u:=(base_jet h u).continuousAt
    have D4:ContinuousAt (fun t:ℝ=>(base h t)^4) u:=B0.pow 4
    have D5:ContinuousAt (fun t:ℝ=>(base h t)^5) u:=B0.pow 5
    have N:ContinuousAt (fun _:ℝ=> -6*(c0 L h K-1)) u:=continuousAt_const
    have E:ContinuousAt (fun t:ℝ=> -6*(c0 L h K-1)/(base h t)^4) u:=
      N.div D4 (show (base h u)^4≠0 from pow_ne_zero _ P.ne')
    have W:ContinuousAt (fun t:ℝ=>48*t^2*(c0 L h K-1)) u:=by fun_prop
    exact E.add (W.div D5 (show (base h u)^5≠0 from pow_ne_zero _ P.ne'))
  have P:ContinuousOn (F L (mass L h)) (Icc h c):=
    fun u hu=>(dF L (mass L h) (hp.trans_le hu.1)).continuousAt.continuousWithinAt
  have Q:ContinuousOn (FD L (mass L h)) (Icc h c):=
    fun u hu=>(ddF L (mass L h) (hp.trans_le hu.1)).continuousAt.continuousWithinAt
  have R:ContinuousOn (FDD L (mass L h)) (Icc h c):=by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    have N:ContinuousAt (fun _:ℝ=>6*mass L h) u:=continuousAt_const
    have D:ContinuousAt (fun v:ℝ=>v^4) u:=by fun_prop
    have E:ContinuousAt (fun v:ℝ=>6*mass L h/v^4) u:=N.div D (show u^4≠0 from pow_ne_zero _ (hp.trans_le hu.1).ne')
    exact continuousAt_const.sub E
  unfold fluxD
  exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul ((B.mul P).add ((A.mul Q).div_const 2))).add
    ((continuousOn_id.pow 3).mul (((C.mul P).add (((continuousOn_const.mul B).mul Q).div_const 2)).add ((A.mul R).div_const 2)))
theorem actual_density_integral {L h K c:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(hc:h<c):
    (∫u in h..c,rawDensity L h K u)= -2*(regularFlux L h K c-regularFlux L h K h):=by
  calc
    _=∫u in h..c,(-2:ℝ)*fluxD L h K u:=by
      apply intervalIntegral.integral_congr_Ioo_of_le hc.le
      intro u hu
      exact actual_density_flux lp hp kp hu.1
    _=_:=by
      rw [intervalIntegral.integral_const_mul]
      have E:ContinuousOn (fluxD L h K) (uIcc h c):=by
        simpa only [uIcc_of_le hc.le] using (actual_fluxD_continuous lp hp K c)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu=>regular_flux_jet lp hp (by rw [uIcc_of_le hc.le] at hu;exact hu.1)) E.intervalIntegrable]
theorem actual_offshell_action {L G β h K c:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(hc:h<c):
    rawAction L G β h K c=
      -(pref G β)*(h^3*K+3*fRad (c0 L h K) h c*c^2*F L (mass L h) c):=by
  unfold rawAction
  rw [actual_density_integral lp hp kp hc,actual_gh_regular lp hp kp hc,actual_flux_bolt lp hp]
  ring
def referencePeriod(L β h K c:ℝ):ℝ:=β*fRad (c0 L h K) h c*redshift L h c
theorem actual_matched_circle {L β h K c:ℝ}(lp:0<L)(hp:0<h)(hc:h<c):
    referencePeriod L β h K c*Real.sqrt (F L 0 c)=β*lapse L h K c:=by
  unfold referencePeriod lapse fRad
  simpa only [mul_assoc] using matched_circle lp hp hc (β*factor (c0 L h K) (c^2-h^2))
def relativeAction(L G β h K c:ℝ):ℝ:=
  rawAction L G β h K c-
    EUaction L G (referencePeriod L β h K c) 0 0 c (euclideanScalar L 0)
theorem actual_reference_action {L G β h K c:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(hc:h<c):
    EUaction L G (referencePeriod L β h K c) 0 0 c (euclideanScalar L 0)=
      -(pref G (referencePeriod L β h K c))*3*c^2*F L 0 c:=by
  have cp:=hp.trans hc
  rw [finite_EU_action (m:=0) lp gp (show (0:ℝ)≤0 by norm_num) cp
    (fun u hu=>thermal_pos L hu) _ (fun u hu=>Euclidean_scalar_on_shell lp hu (thermal_pos L hu))]
  unfold pref FD
  simp;ring
theorem actual_finite_relative {L G β h K c:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(kp:0<K)(hc:h<c):
    relativeAction L G β h K c=
      pref G β*(3*fRad (c0 L h K) h c*redshift L h c*mass L h/(1+redshift L h c)-h^3*K):=by
  rw [relativeAction,actual_offshell_action lp hp kp hc,actual_reference_action lp gp hp hc]
  have T:=thermal_pos L (hp.trans hc)
  have B:=AdS5CFT4.Moduli.Global.outside_pos lp hp hc
  have H: redshift L h c^2=F L (mass L h) c/F L 0 c:=Real.sq_sqrt (div_pos B T).le
  have F0: F L (mass L h) c=F L 0 c*redshift L h c^2:=by rw [H];field_simp [T.ne']
  have C0:=cutoff_shift lp hp hc
  rw [F0]
  unfold pref referencePeriod
  linear_combination (3*(β*(2*Real.pi^2)/(8*Real.pi*G))*fRad (c0 L h K) h c*redshift L h c)*C0
theorem actual_factor_limit(c h:ℝ):Tendsto (fRad c h) atTop (𝓝 1):=by
  have P:Tendsto (fun u:ℝ=>u^2+(1-h^2)) atTop atTop:=
    (tendsto_pow_atTop (by decide:2≠0)).atTop_add tendsto_const_nhds
  have Q:Tendsto (fun u:ℝ=>(base h u)^3) atTop atTop:=by
    have T:Tendsto (fun v:ℝ=>v^3) atTop atTop:=tendsto_pow_atTop (by decide:3≠0)
    apply (T.comp P).congr
    intro u
    change (u^2+(1-h^2))^3=(base h u)^3
    rw [show u^2+(1-h^2)=base h u by unfold base;ring]
  unfold fRad factor
  have A:= (tendsto_const_nhds (x:=(c-1))).div_atTop Q
  simpa only [add_zero,base] using A.const_add 1
theorem actual_smooth_offshell_limit {L G h K:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(kp:0<K):
    Tendsto (relativeAction L G (2*Real.pi/K) h K) atTop
      (𝓝 (AdS5CFT4.Gauge.SphericalBolt.fixedAction L G (2*Real.pi/K) h)):=by
  have C:=actual_factor_limit (c0 L h K) h
  have S:=redshift_limit lp hp
  have A:=(((C.const_mul 3).mul S).mul_const (mass L h)).div (S.const_add 1) (by norm_num:(1+1:ℝ)≠0)
  have B: Tendsto (fun c=>pref G (2*Real.pi/K)*(3*fRad (c0 L h K) h c*redshift L h c*mass L h/(1+redshift L h c)-h^3*K))
    atTop (𝓝 (pref G (2*Real.pi/K)*(3*1*1*mass L h/(1+1)-h^3*K))):=
    (A.sub_const (h^3*K)).const_mul _
  have E:pref G (2*Real.pi/K)*(3*1*1*mass L h/(1+1)-h^3*K)=
      AdS5CFT4.Gauge.SphericalBolt.fixedAction L G (2*Real.pi/K) h:=by
    rw [AdS5CFT4.Gauge.SphericalBolt.fixedAction,excess_energy_eq lp gp hp,horizon_entropy hp]
    unfold pref
    field_simp [Real.pi_ne_zero,kp.ne',gp.ne'];ring
  rw [E] at B
  apply B.congr'
  filter_upwards [eventually_gt_atTop h] with c hc
  exact (actual_finite_relative lp gp hp kp hc).symm
#print axioms actual_offshell_action
#print axioms actual_finite_relative
#print axioms actual_smooth_offshell_limit
end AdS5CFT4.Gauge.SphericalOffshell

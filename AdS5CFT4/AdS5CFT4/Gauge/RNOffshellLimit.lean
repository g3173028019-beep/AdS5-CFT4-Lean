import AdS5CFT4.Gauge.RNOffshellAction
import AdS5CFT4.Moduli.D3RoundAction
/-! Matched thermal-AdS subtraction of the genuine smooth
fixed-charge action. The older actual pure-AdS reference
action is reused; the new charged lapse and Maxwell surface
term have already been integrated independently. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Filter Set
open scoped Topology
open AdS5CFT4.Moduli.Global (F FD EUaction finite_EU_action thermal_pos euclideanScalar Euclidean_scalar_on_shell)
open AdS5CFT4.Moduli.Global.RN (mass qSq)
def redshift(L h a c:ℝ):ℝ:=sqrt (f L h a c/F L 0 c)
def referencePeriod(L β h a K c:ℝ):ℝ:=β*n L h a K c*redshift L h a c
def relativeAction(L G β h a K c:ℝ):ℝ:=
  rawAction L G β h a K c-EUaction L G (referencePeriod L β h a K c) 0 0 c (euclideanScalar L 0)
theorem actual_reference{L G β h a K c:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(hc:h<c):
    EUaction L G (referencePeriod L β h a K c) 0 0 c (euclideanScalar L 0)=
      -2*pref G (referencePeriod L β h a K c)*(3*c^2*F L 0 c):=by
  have cp:=hp.trans hc
  rw [finite_EU_action (m:=0) lp gp (show (0:ℝ)≤0 by norm_num) cp
    (fun u hu=>thermal_pos L hu) _ (fun u hu=>Euclidean_scalar_on_shell lp hu (thermal_pos L hu))]
  unfold pref FD
  simp;ring
theorem actual_matched_period{L h a K c:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hc:h<c)(β:ℝ):
    referencePeriod L β h a K c*sqrt (F L 0 c)=β*N L h a K c:=by
  have fp:=f_ext_pos lp hp T hc
  have F0:=thermal_pos L (hp.trans hc)
  unfold referencePeriod redshift N
  rw [sqrt_div fp.le]
  field_simp [(sqrt_pos.mpr F0).ne']
theorem metric_difference{L h a c:ℝ}(cp:0<c):
    c^2*(F L 0 c-f L h a c)=mass L h a-qSq a/c^2:=by
  unfold F f AdS5CFT4.Moduli.Global.RN.lapse AdS5CFT4.Moduli.Charge.blackF qSq
  field_simp [cp.ne'];ring
theorem actual_relative_finite{L G β h a K c:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hc:h<c):
    relativeAction L G β h a K c=2*pref G β*
      (3*n L h a K c*redshift L h a c*(mass L h a-qSq a/c^2)/(1+redshift L h a c)-h^3*K):=by
  rw [relativeAction,actual_raw_canonical lp hp kp T hc,actual_reference lp gp hp hc]
  have cp:=hp.trans hc
  have fp:=f_ext_pos lp hp T hc
  have F0:=thermal_pos L cp
  have s0:0<redshift L h a c:=sqrt_pos.mpr (div_pos fp F0)
  have E:redshift L h a c^2=f L h a c/F L 0 c:=sq_sqrt (div_pos fp F0).le
  have F2:f L h a c=F L 0 c*redshift L h a c^2:=by rw [E];field_simp [F0.ne']
  have D:=metric_difference (L:=L) (h:=h) (a:=a) cp
  rw [F2] at D
  have P:pref G (referencePeriod L β h a K c)=pref G β*n L h a K c*redshift L h a c:=by
    unfold pref referencePeriod;ring
  rw [P,F2]
  field_simp [show 1+redshift L h a c≠0 by positivity]
  field_simp [cp.ne'] at D
  linear_combination (3*pref G β*n L h a K c*redshift L h a c)*D
theorem ratio_limit{L h a:ℝ}(lp:0<L):
    Tendsto (fun c=>f L h a c/F L 0 c) atTop (𝓝 1):=by
  have A:Tendsto (fun c:ℝ=>mass L h a/c^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide:2≠0))
  have B:Tendsto (fun c:ℝ=>qSq a/c^4) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide:4≠0))
  have C:Tendsto (F L 0) atTop atTop:=by
    have W:Tendsto (fun c:ℝ=>c^2) atTop atTop:=tendsto_pow_atTop (by decide:2≠0)
    have E: Tendsto (fun c:ℝ=>(1/L^2)*c^2+1) atTop atTop:=
      (W.const_mul_atTop (show 0<(1/L^2:ℝ) by positivity)).atTop_add tendsto_const_nhds
    apply E.congr
    intro c;unfold F;ring
  have E:=((A.sub B).div_atTop C).const_sub 1
  simp only [sub_zero] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c cp
  have F0:=thermal_pos L cp
  unfold f AdS5CFT4.Moduli.Global.RN.lapse AdS5CFT4.Moduli.Charge.blackF F qSq
  field_simp [(thermal_pos L cp).ne',cp.ne',lp.ne']
  ring
theorem redshift_limit{L h a:ℝ}(lp:0<L):Tendsto (redshift L h a) atTop (𝓝 1):=by
  unfold redshift
  simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (ratio_limit (h:=h) (a:=a) lp)
theorem n_limit{L h a K:ℝ}:Tendsto (n L h a K) atTop (𝓝 1):=by
  have E: Tendsto (fun r:ℝ=>(c0 L h a K-1)*h^4/r^4) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide:4≠0))
  have J:=E.const_add 1
  simp only [add_zero] at J
  apply J.congr
  intro r;unfold n n0;ring
def energy(L G h a:ℝ):ℝ:=3*Real.pi*mass L h a/(8*G)
def entropy(G h:ℝ):ℝ:=Real.pi^2*h^3/(2*G)
def fixedAction(L G β h a:ℝ):ℝ:=β*energy L G h a-entropy G h
theorem canonical_limit{L G h a K:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(kp:0<K)(T:0<d0 L h a):
    Tendsto (relativeAction L G (2*Real.pi/K) h a K) atTop
      (𝓝 (fixedAction L G (2*Real.pi/K) h a)):=by
  have S:=redshift_limit (h:=h) (a:=a) lp
  have N0:=n_limit (L:=L) (h:=h) (a:=a) (K:=K)
  have Q:Tendsto (fun c:ℝ=>qSq a/c^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide:2≠0))
  have B:=(((N0.const_mul 3).mul S).mul (Q.const_sub (mass L h a))).div (S.const_add 1) (by norm_num:(1+1:ℝ)≠0)
  have A: Tendsto (fun c=>2*pref G (2*Real.pi/K)*
      (3*n L h a K c*redshift L h a c*(mass L h a-qSq a/c^2)/(1+redshift L h a c)-h^3*K))
      atTop (𝓝 (2*pref G (2*Real.pi/K)*(3*1*1*(mass L h a-0)/(1+1)-h^3*K))):=
    (B.sub_const (h^3*K)).const_mul _
  have E:2*pref G (2*Real.pi/K)*(3*1*1*(mass L h a-0)/(1+1)-h^3*K)=
      fixedAction L G (2*Real.pi/K) h a:=by
    unfold pref fixedAction energy entropy
    field_simp [gp.ne',kp.ne',Real.pi_ne_zero];ring
  rw [E] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop h] with c hc
  exact (actual_relative_finite lp gp hp kp T hc).symm
#print axioms actual_matched_period
#print axioms canonical_limit
end AdS5CFT4.Gauge.RNOffshell

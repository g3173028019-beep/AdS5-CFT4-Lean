import AdS5CFT4.Gauge.CompactHyperBFRadial
/-! Literal normalizable BF-bound radial trial on a finite-volume
hyperbolic quotient. The radial function r⁻² is a true static
zero-source regular solution at T=1/(2π), not only a variational
test function. Its actual boundary-counterterm-renormalized
quadratic energy is negative at all colder nonextremal bolts. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization.ReplicaBlackHole (H mass f fd f_der hpos exterior one)
def trial(r:ℝ):ℝ:=1/r^2
theorem actual_trial_jet {r:ℝ}(hr:0<r):HasDerivAt trial (-2/r^3) r:=by
  unfold trial
  apply ((hasDerivAt_const r (1:ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')).congr_deriv
  field_simp [hr.ne'] <;>ring
def current(m:ℝ)(r:ℝ):ℝ:=r^3*f m r*deriv trial r
theorem actual_current {r:ℝ}(hr:0<r)(m:ℝ):current m r= -2*f m r:=by
  unfold current
  rw [(actual_trial_jet hr).deriv]
  field_simp [hr.ne'] <;>ring
theorem actual_KG_residual {r:ℝ}(hr:0<r)(m:ℝ):
    deriv (current m) r+4*r^3*trial r= -4*m/r^3:=by
  have A:(current m)=ᶠ[𝓝 r] (fun t=> -2*f m t):=by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact actual_current ht m
  rw [A.deriv_eq,((f_der hr m).const_mul (-2)).deriv]
  unfold fd trial
  field_simp [hr.ne'] <;>ring
theorem actual_q1_zero_mode {r:ℝ}(hr:1<r):
    deriv (current (mass (H 1))) r+4*r^3*trial r=0:=by
  rw [actual_KG_residual (by linarith),one]
  norm_num [mass]
theorem actual_zero_log_source:
    Tendsto (fun r:ℝ=>r^2*trial r) atTop (𝓝 1) ∧
      Tendsto (fun r:ℝ=>r^2*trial r/log r) atTop (𝓝 0):=by
  have E:(fun r:ℝ=>r^2*trial r)=ᶠ[atTop] (fun _=>1):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    unfold trial
    field_simp [hr.ne']
  constructor
  · exact tendsto_const_nhds.congr' E.symm
  · exact (tendsto_log_atTop.const_div_atTop (1:ℝ)).congr'
      (E.mono fun r hr=>by dsimp at hr ⊢;rw [hr])
theorem actual_bolt_trial {h:ℝ}(hh:0<h):
    HasDerivAt (fun s=>trial (h+s^2)) 0 0 ∧ trial h>0:=by
  constructor
  · have A:=((hasDerivAt_pow 2 (0:ℝ)).const_add h)
    have B:HasDerivAt (fun s:ℝ=>h+s^2) 0 0:=by simpa using A
    have N:(h+(0:ℝ)^2)^2≠0:=by positivity
    have J:= (hasDerivAt_const (0:ℝ) (1:ℝ)).div (B.pow 2) N
    change HasDerivAt (fun s=>trial (h+s^2)) _ 0 at J
    apply J.congr_deriv
    ring
  · unfold trial;positivity

def primitive(m r:ℝ):ℝ:=2/r^2+m/r^4
theorem actual_trial_density {r:ℝ}(hr:0<r)(m:ℝ):bare m trial r= -4/r^3-4*m/r^5:=by
  unfold bare
  rw [(actual_trial_jet hr).deriv]
  unfold f trial
  field_simp [hr.ne'] <;>ring
theorem primitive_jet {r:ℝ}(hr:0<r)(m:ℝ):HasDerivAt (primitive m) (-4/r^3-4*m/r^5) r:=by
  unfold primitive
  apply (((hasDerivAt_const r (2:ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')).add
    ((hasDerivAt_const r m).div (hasDerivAt_pow 4 r) (pow_ne_zero _ hr.ne'))).congr_deriv
  field_simp [hr.ne'] <;>ring
theorem actual_bare_integral {h R:ℝ}(hh:0<h)(hR:h≤R):
    (∫r in h..R,bare (mass h) trial r)=primitive (mass h) R-primitive (mass h) h:=by
  have C:ContinuousOn (fun r:ℝ=> -4/r^3-4*mass h/r^5) (Icc h R):=by
    have A:ContinuousOn (fun r:ℝ=>r) (Icc h R):=continuous_id.continuousOn
    have N3(r:ℝ)(hr:r∈Icc h R):(r^3:ℝ)≠0:=pow_ne_zero _ (hh.trans_le hr.1).ne'
    have N5(r:ℝ)(hr:r∈Icc h R):(r^5:ℝ)≠0:=pow_ne_zero _ (hh.trans_le hr.1).ne'
    exact ((continuousOn_const.div (A.pow 3) (fun r hr=>by change r^3≠0;exact N3 r hr)).sub
      (continuousOn_const.div (A.pow 5) (fun r hr=>by change r^5≠0;exact N5 r hr)))
  rw [intervalIntegral.integral_congr (g:=fun r=> -4/r^3-4*mass h/r^5) (fun r hr=>by
    rw [uIcc_of_le hR] at hr;exact actual_trial_density (hh.trans_le hr.1) _)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr;rw [uIcc_of_le hR] at hr;exact primitive_jet (hh.trans_le hr.1) _
  · exact C.intervalIntegrable_of_Icc hR

theorem actual_metric_ratio_limit(m:ℝ):
    Tendsto (fun r:ℝ=>f m r/r^2) atTop (𝓝 1):=by
  have A: Tendsto (fun r:ℝ=>r^2) atTop atTop:=tendsto_pow_atTop (by decide)
  have B: Tendsto (fun r:ℝ=>r^4) atTop atTop:=tendsto_pow_atTop (by decide)
  have J:=((tendsto_const_nhds (x:=(1:ℝ))).sub (A.const_div_atTop (1:ℝ))).sub (B.const_div_atTop m)
  simp only [sub_zero] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold f
  field_simp [hr.ne'] <;>ring
theorem actual_trial_ct_limit(m:ℝ):Tendsto (fun r=>ct m trial r) atTop (𝓝 2):=by
  have J: Tendsto (fun r=>2*sqrt (f m r/r^2)) atTop (𝓝 2):=by
    simpa using (((continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto.comp (actual_metric_ratio_limit m)).const_mul 2)
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold ct trial
  by_cases F:0≤f m r
  · rw [sqrt_div F,sqrt_sq hr.le];field_simp [hr.ne'] <;>ring
  · have Z: f m r≤0:=le_of_not_ge F
    have Z':f m r/r^2≤0:=div_nonpos_of_nonpos_of_nonneg Z (sq_nonneg r)
    simp [sqrt_eq_zero_of_nonpos Z,sqrt_eq_zero_of_nonpos Z']
theorem actual_renorm_trial {h:ℝ}(hh:0<h):
    Tendsto (fun R=>action h R trial) atTop (𝓝 (1-1/h^2)):=by
  have A: Tendsto (fun r:ℝ=>r^2) atTop atTop:=tendsto_pow_atTop (by decide)
  have B: Tendsto (fun r:ℝ=>r^4) atTop atTop:=tendsto_pow_atTop (by decide)
  have C:Tendsto (primitive (mass h)) atTop (𝓝 0):=by
    unfold primitive
    simpa using (A.const_div_atTop (2:ℝ)).add (B.const_div_atTop (mass h))
  have J: Tendsto (fun R=>primitive (mass h) R-primitive (mass h) h+ct (mass h) trial R)
      atTop (𝓝 (0-primitive (mass h) h+2)):=(C.sub_const _).add (actual_trial_ct_limit _)
  have E:0-primitive (mass h) h+2=1-1/h^2:=by unfold primitive mass;field_simp [hh.ne'] <;>ring
  rw [E] at J
  apply J.congr'
  filter_upwards [eventually_ge_atTop h] with R hR
  unfold action
  rw [actual_bare_integral hh hR]
theorem actual_cold_negative {q:ℝ}(hq:1<q):
    ∃v<0,Tendsto (fun R=>action (H q) R trial) atTop (𝓝 v):=by
  have qp:0<q:=by linarith
  have hh:=hpos qp
  have M:mass (H q)<0:=(actual_q_mass_sign qp).2.1.mpr hq
  have Z:1-1/(H q)^2<0:=by
    have h2:0<(H q)^2:=sq_pos_of_pos hh
    apply (sub_neg.mpr _)
    apply (lt_div_iff₀ h2).mpr
    unfold mass at M
    have :=neg_of_mul_neg_right M h2.le
    linarith
  exact ⟨_,Z,actual_renorm_trial hh⟩
#print axioms actual_KG_residual
#print axioms actual_q1_zero_mode
#print axioms actual_zero_log_source
#print axioms actual_renorm_trial
#print axioms actual_cold_negative
end AdS5CFT4.Gauge.CompactHyperBF

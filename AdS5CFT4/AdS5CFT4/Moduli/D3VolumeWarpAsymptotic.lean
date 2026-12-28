import AdS5CFT4.Moduli.D3VolumeWarpProper
/-! True D3 throat deformation asymptotic and the linearized massive
singlet. In the actual full D3 trajectory the small-r perturbation
is precisely the Δ=8 growing irrelevant mode when viewed from the
near-throat Poincare chart; it is not a literal asymptotically AdS
boundary at r=∞. The full solution decompactifies there. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real Filter Set
open scoped Topology

theorem full_radius_fourth {L r:ℝ}(lp:0<L)(rp:0<r):
    (breathingRadius L (fullU L r))^4=L^4+r^4:=by
  unfold breathingRadius
  rw [mul_pow,←exp_natCast_mul]
  push_cast
  rw [fullU_exp lp rp]
  field_simp [lp.ne']

theorem near_radius_limit {L:ℝ}(lp:0<L):
    Tendsto (fullU L) (𝓝[>]0) (𝓝 0):=by
  have c:ContinuousAt (fullU L) 0:=by unfold fullU;fun_prop (disch:=first | exact lp.ne' | positivity)
  have e:fullU L 0=0:=by simp [fullU,lp.ne']
  simpa [e] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem log_one_plus_ratio:Tendsto (fun x:ℝ=>log (1+x)/x) (𝓝[>]0) (𝓝 1):=by
  have j:HasDerivAt (fun x:ℝ=>log (1+x)) 1 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num))
  have z:=j.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have eq:slope (fun x:ℝ=>log (1+x)) 0=(fun x:ℝ=>log (1+x)/x):=by
    funext x;simp [slope_def_field]
  rw [eq] at z
  exact z

theorem near_breathing_coefficient {L:ℝ}(lp:0<L):
    Tendsto (fun r=>fullU L r/r^4) (𝓝[>]0) (𝓝 (1/(4*L^4))):=by
  have T:Tendsto (fun r:ℝ=>r^4/L^4) (𝓝[>]0) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have c:Continuous (fun r:ℝ=>r^4/L^4):=by fun_prop
      simpa using c.continuousAt (x:=0).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change 0<r^4/L^4
      exact div_pos (pow_pos hr _) (pow_pos lp _)
  have j:= (log_one_plus_ratio.comp T).div_const (4*L^4)
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp:0<r:=hr
  dsimp only [Function.comp_apply,fullU]
  field_simp [lp.ne',rp.ne']

theorem original_throat_Poincare_mode {L:ℝ}(lp:0<L):
    Tendsto (fun z=>z^4*fullU L (L^2/z)) atTop (𝓝 (L^4/4)):=by
  have T:Tendsto (fun z:ℝ=>L^2/z) atTop (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (L^2)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      exact div_pos (sq_pos_of_pos lp) hz
  have j:=(near_breathing_coefficient lp).comp T
  have j':Tendsto (fun z=>L^8*(fullU L (L^2/z)/(L^2/z)^4)) atTop (𝓝 (L^4/4)):=by
    have h:=j.const_mul (L^8)
    have e:L^8*(1/(4*L^4))=L^4/4:=by field_simp [lp.ne']
    rw [e] at h
    exact h
  apply j'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  field_simp [lp.ne',hz.ne']

theorem exterior_radius_divergence {L:ℝ}(lp:0<L):
    Tendsto (fun r=>breathingRadius L (fullU L r)) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop (max b 0)] with r hr
  have rp:0<r:=(le_max_right b 0).trans_lt hr
  have h:=full_radius_fourth lp rp
  have z:0<breathingRadius L (fullU L r):=by unfold breathingRadius;positivity
  have e:r^4≤(breathingRadius L (fullU L r))^4:=by rw [h];linarith [sq_nonneg (L^2)]
  have ee:r≤breathingRadius L (fullU L r):=(pow_le_pow_iff_left₀ rp.le z.le (by decide:4≠0)).mp e
  exact (le_max_left b 0).trans (hr.le.trans ee)

/-- Actual linearized homogeneous scalar KG equation in AdS proper
radial coordinate, with the independently established breathing
force derivative. Its two exponentials carry Δ=8 source/response
falloffs in z∝exp(−ρ/L). -/
def linearMode(L p r:ℝ):ℝ:=exp (p*r/L)
theorem linearMode_jet(L p r:ℝ):
    HasDerivAt (linearMode L p) (p/L*linearMode L p r) r:=by
  unfold linearMode
  apply (((hasDerivAt_id r).const_mul p).div_const L).exp.congr_deriv
  simp;ring
theorem linearMode_second(L p r:ℝ):
    HasDerivAt (deriv (linearMode L p)) ((p/L)^2*linearMode L p r) r:=by
  have e:deriv (linearMode L p)=(fun t=>p/L*linearMode L p t):=
    funext (fun t=>(linearMode_jet L p t).deriv)
  rw [e]
  apply ((linearMode_jet L p r).const_mul (p/L)).congr_deriv
  ring
theorem actual_linear_mode {L:ℝ}(lp:0<L)(p r:ℝ):
    deriv (deriv (linearMode L p)) r+4/L*deriv (linearMode L p) r=
      32/L^2*linearMode L p r↔p=4∨p= -8:=by
  rw [(linearMode_second L p r).deriv,(linearMode_jet L p r).deriv]
  have nz:linearMode L p r≠0:=exp_ne_zero _
  constructor
  · intro h
    field_simp [lp.ne'] at h
    have e:(p-4)*(p+8)=0:=by nlinarith [h]
    rcases mul_eq_zero.mp e with u|u
    · left;linarith
    · right;linarith
  · rintro (rfl|rfl) <;>ring
#print axioms original_throat_Poincare_mode
#print axioms exterior_radius_divergence
#print axioms actual_linear_mode
end AdS5CFT4.Moduli.VolumeWarp

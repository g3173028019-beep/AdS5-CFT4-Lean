import AdS5CFT4.Gauge.AxionPlasmaKubo
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Actual normalizable stationary radial response. For a normalized
asymptotically AdS5 proper-radial end, the true stationary derivative
has e^{-4ρ/L} falloff, hence the primitive can be shifted to zero UV
source without changing the horizon ingoing derivative or flux. 
The equality to the retarded zero-frequency Kubo limit remains the
physical input, as distinguished from this classical stationary row. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.MagneticHot
open scoped Topology
structure UVReg (L:ℝ)(m:Warp):Prop where
  lapse:Tendsto (fun r=>m.n r/exp (r/L)) atTop (𝓝 1)
  longitudinal:Tendsto (fun r=>m.z r/exp (r/L)) atTop (𝓝 1)
  transverse:Tendsto (fun r=>m.w r/exp (r/L)) atTop (𝓝 1)
theorem weight_UV {L:ℝ}{m:Warp}{φ:ℝ→ℝ}(reg:Regular m φ)(u:UVReg L m)(c:Pol):
    Tendsto (fun r=>weight c m r/exp (4*r/L)) atTop (𝓝 1):=by
  have e(r:ℝ):exp (4*r/L)=(exp (r/L))^4:=by
    rw [←Real.exp_nat_mul]
    congr 1;push_cast;ring
  cases c
  · have T:=(u.lapse.mul (u.transverse.pow 4)).div u.longitudinal (by norm_num)
    change Tendsto (fun r=>(m.n r/exp (r/L))*(m.w r/exp (r/L))^4/(m.z r/exp (r/L))) atTop (𝓝 ((1:ℝ)*1^4/1)) at T
    norm_num at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    obtain ⟨n,z,w⟩:=reg.positive r rp
    rw [e];unfold weight horizonK
    field_simp [(exp_pos _).ne',n.ne',z.ne',w.ne'] <;>ring
  · have T:=((u.lapse.mul u.longitudinal).mul (u.transverse.pow 2))
    apply (show Tendsto (fun r=>(m.n r/exp (r/L))*(m.z r/exp (r/L))*(m.w r/exp (r/L))^2) atTop (𝓝 1) by simpa using T).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    obtain ⟨n,z,w⟩:=reg.positive r rp
    rw [e];unfold weight horizonK
    field_simp [(exp_pos _).ne',n.ne',z.ne',w.ne'] <;>ring
def radRate(c:Pol)(m:Warp)(E r:ℝ):ℝ:=E*horizonK c m 0/weight c m r
theorem rate_UV {L:ℝ}{m:Warp}{φ:ℝ→ℝ}(reg:Regular m φ)(u:UVReg L m)(c:Pol)(E:ℝ):
    Tendsto (fun r=>radRate c m E r*exp (4*r/L)) atTop (𝓝 (E*horizonK c m 0)):=by
  have T:=(tendsto_const_nhds (x:=E*horizonK c m 0)).div (weight_UV reg u c) (by norm_num)
  change Tendsto (fun r=>E*horizonK c m 0/(weight c m r/exp (4*r/L))) atTop (𝓝 (E*horizonK c m 0/1)) at T
  simp only [div_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold radRate
  field_simp [(weight_pos reg rp c).ne',(exp_pos _).ne'] <;>ring
theorem profile_UV {L:ℝ}{m:Warp}{φ:ℝ→ℝ}(lp:0<L)(reg:Regular m φ)(u:UVReg L m)(c:Pol)(E:ℝ):
    Tendsto (profile c m E) atTop (𝓝 (limUnder atTop (profile c m E))) :=by
  let A:=|E*horizonK c m 0|+1
  have F:∀ᶠt:ℝ in atTop,|radRate c m E t*exp (4*t/L)|<A:=(rate_UV reg u c E).abs.eventually (gt_mem_nhds (by dsimp [A];linarith))
  obtain ⟨a,bd⟩:=eventually_atTop.mp F
  let b:=max 1 a
  have p {x:ℝ}(hx:b<x):0<x:=(zero_lt_one.trans_le (le_max_left _ _)).trans hx
  have C:ContinuousOn (radRate c m E) (Ioi 0):=by
    intro r rp
    unfold radRate
    exact (continuousAt_const.div (weight_cont reg rp c) (weight_pos reg rp c).ne').continuousWithinAt
  have I:IntegrableOn (radRate c m E) (Ioi b):=by
    apply ((integrableOn_exp_mul_Ioi (by exact div_neg_of_neg_of_pos (by norm_num:-(4:ℝ)<0) lp) b).const_mul A).mono'
    · exact (C.mono (fun _ hx=>p hx)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have H:=bd t ((le_max_right 1 a).trans ht.le)
      rw [abs_mul,abs_of_pos (exp_pos _)] at H
      change ‖radRate c m E t‖≤A*exp ((-4/L)*t)
      rw [Real.norm_eq_abs,show (-4/L)*t= -(4*t/L) by ring,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
      exact H.le
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht=>profile_jet reg (p ht) c E) I
def normalizedProfile(c:Pol)(m:Warp)(E r:ℝ):ℝ:=profile c m E r-limUnder atTop (profile c m E)
theorem profile_zero_source {L:ℝ}{m:Warp}{φ:ℝ→ℝ}(lp:0<L)(reg:Regular m φ)(u:UVReg L m)(c:Pol)(E:ℝ):
    Tendsto (normalizedProfile c m E) atTop (𝓝 0):=by
  unfold normalizedProfile
  simpa using (profile_UV lp reg u c E).sub_const (limUnder atTop (profile c m E))
theorem normalized_unchanged {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(c:Pol)(E:ℝ):
    deriv (normalizedProfile c m E) r=deriv (profile c m E) r:=by
  change deriv (fun x=>profile c m E x-limUnder atTop (profile c m E)) r=deriv (profile c m E) r
  rw [((profile_jet reg rp c E).sub_const _).deriv,(profile_jet reg rp c E).deriv]
#print axioms weight_UV
#print axioms profile_zero_source
#print axioms normalized_unchanged
end AdS5CFT4.Gauge.AxionPlasma

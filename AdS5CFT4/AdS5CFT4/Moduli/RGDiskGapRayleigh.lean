import AdS5CFT4.Moduli.RGDiskConformal
import AdS5CFT4.Moduli.RenyiRebuiltBFAngular
/-! True conformal TT quadratic form. A translated/dilated compact
polynomial bump has an actual Rayleigh quotient converging to
a²/L⁴ from above; no smaller quadratic energy is possible.
This is the mass-gap threshold in the specified tensor radial
quadratic form, not a theorem about every field theory state.
Reuse only the previously proved generic bump integrals. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Set Filter MeasureTheory
open AdS5CFT4.Moduli.RenyiRebuilt (bump dbump measured_bump bump_jet)
open scoped Topology Interval
def trial(R B z:ℝ):ℝ:=bump ((z-R)/B)
def trialD(R B z:ℝ):ℝ:=dbump ((z-R)/B)/B
theorem trial_jet(R B z:ℝ):HasDerivAt (trial R B) (trialD R B z) z:=by
  apply ((bump_jet ((z-R)/B)).comp z (((hasDerivAt_id z).sub_const R).div_const B)).congr_deriv
  unfold trialD;ring
theorem actual_trial_norm {R B:ℝ}(bp:0<B):
    (∫z in R..R+B,trial R B z^2)=B/630:=by
  have h(w:ℝ):HasDerivAt (fun z:ℝ=>(z-R)/B) (1/B) w:=((hasDerivAt_id w).sub_const R).div_const B
  have c:Continuous (fun z=>bump z^2):=by unfold bump;fun_prop
  have e:=intervalIntegral.integral_comp_mul_deriv (a:=R) (b:=R+B) (fun w _=>h w) continuousOn_const c
  change (∫z in R..R+B,trial R B z^2*(1/B))=∫t in (R-R)/B..(R+B-R)/B,bump t^2 at e
  rw [intervalIntegral.integral_mul_const,sub_self,zero_div,show (R+B-R)/B=1 by field_simp [bp.ne'] <;>ring,measured_bump.1] at e
  field_simp [bp.ne'] at e ⊢
  linear_combination e
theorem actual_trial_grad {R B:ℝ}(bp:0<B):
    (∫z in R..R+B,trialD R B z^2)=2/(105*B):=by
  have h(w:ℝ):HasDerivAt (fun z:ℝ=>(z-R)/B) (1/B) w:=((hasDerivAt_id w).sub_const R).div_const B
  have c:Continuous (fun z=>dbump z^2):=by unfold dbump;fun_prop
  have e:=intervalIntegral.integral_comp_mul_deriv (a:=R) (b:=R+B) (fun w _=>h w) continuousOn_const c
  change (∫z in R..R+B,dbump ((z-R)/B)^2*(1/B))=∫t in (R-R)/B..(R+B-R)/B,dbump t^2 at e
  rw [intervalIntegral.integral_mul_const,sub_self,zero_div,show (R+B-R)/B=1 by field_simp [bp.ne'] <;>ring,measured_bump.2] at e
  have er(z:ℝ):trialD R B z^2=(dbump ((z-R)/B)^2)*(1/B^2):=by unfold trialD;ring
  simp_rw [er,intervalIntegral.integral_mul_const]
  field_simp [bp.ne'] at e ⊢
  linear_combination e
theorem schrodinger_cont {L a R B:ℝ}(lp:0<L)(ap:0<a)(rp:0<R)(bp:0≤B):
    ContinuousOn (schrodinger L a) (Icc R (R+B)):=by
  apply ContinuousOn.congr (f:=fun z=>k L a^2*(1+15/(4*sinh (k L a*z)^2)+1/(4*cosh (k L a*z)^2)))
  · have c:Continuous (fun z=>sinh (k L a*z)):=by fun_prop
    have d:Continuous (fun z=>cosh (k L a*z)):=by fun_prop
    have e:ContinuousOn (fun z=>15/(4*sinh (k L a*z)^2)) (Icc R (R+B)):=by
      apply continuousOn_const.div ((c.pow 2).const_mul 4).continuousOn
      intro z hz
      change 4*sinh (k L a*z)^2≠0
      exact (mul_pos (by norm_num) (sq_pos_of_pos (sinh_pos_iff.mpr (mul_pos (kpos lp ap) (lt_of_lt_of_le rp hz.1))))).ne'
    have q:ContinuousOn (fun z=>1/(4*cosh (k L a*z)^2)) (Icc R (R+B)):=by
      apply continuousOn_const.div ((d.pow 2).const_mul 4).continuousOn
      intro z hz
      change 4*cosh (k L a*z)^2≠0
      positivity
    exact ((continuousOn_const.add e).add q).const_mul _
  · intro z hz;exact (actual_schrodinger lp ap (lt_of_lt_of_le rp hz.1))
def Rayleigh(L a R B:ℝ):ℝ:=(∫z in R..R+B,trialD R B z^2+
    schrodinger L a z*trial R B z^2)/(∫z in R..R+B,trial R B z^2)
theorem Rayleigh_bounds {L a R B:ℝ}(lp:0<L)(ap:0<a)(rp:0<R)(bp:0<B)(δ:ℝ)
    (bound:∀z∈Icc R (R+B),schrodinger L a z≤k L a^2+δ):
    k L a^2≤Rayleigh L a R B ∧ Rayleigh L a R B≤k L a^2+δ+12/B^2:=by
  have tr:Continuous (trial R B):=by unfold trial bump;fun_prop
  have td:Continuous (trialD R B):=by unfold trialD dbump;fun_prop
  have K:=schrodinger_cont lp ap rp bp.le
  have ab:R≤R+B:=by linarith
  have I1:IntervalIntegrable (fun z=>trial R B z^2) volume R (R+B):=(tr.pow 2).intervalIntegrable _ _
  have I2:IntervalIntegrable (fun z=>trialD R B z^2) volume R (R+B):=(td.pow 2).intervalIntegrable _ _
  have I3:IntervalIntegrable (fun z=>schrodinger L a z*trial R B z^2) volume R (R+B):=
    (K.mul (tr.pow 2).continuousOn).intervalIntegrable_of_Icc ab
  have low: (∫z in R..R+B,k L a^2*trial R B z^2)≤∫z in R..R+B,schrodinger L a z*trial R B z^2:=by
    apply intervalIntegral.integral_mono_on ab (I1.const_mul _) I3
    intro z hz
    exact mul_le_mul_of_nonneg_right (strict_gap lp ap (lt_of_lt_of_le rp hz.1)).le (sq_nonneg _)
  have high:(∫z in R..R+B,schrodinger L a z*trial R B z^2)≤∫z in R..R+B,(k L a^2+δ)*trial R B z^2:=by
    apply intervalIntegral.integral_mono_on ab I3 (I1.const_mul _)
    intro z hz;exact mul_le_mul_of_nonneg_right (bound z hz) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul,actual_trial_norm bp] at low high
  unfold Rayleigh;rw [intervalIntegral.integral_add I2 I3,actual_trial_grad bp,actual_trial_norm bp]
  constructor
  · apply (le_div_iff₀ (show 0<B/630 by positivity)).mpr
    linarith [show 0≤2/(105*B) by positivity]
  · apply (div_le_iff₀ (show 0<B/630 by positivity)).mpr
    have eq:(k L a^2+δ+12/B^2)*(B/630)=(k L a^2+δ)*(B/630)+2/(105*B):=by field_simp [bp.ne'] <;>ring
    rw [eq];linarith
theorem mass_gap_sharp {L a:ℝ}(lp:0<L)(ap:0<a):
    Tendsto (fun b=>Rayleigh L a b b) atTop (𝓝 (k L a^2)):=by
  apply tendsto_order.2;constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b bp
    have C:=schrodinger_cont lp ap bp bp.le
    obtain ⟨M,m⟩:=isCompact_Icc.bddAbove_image C
    have bound:∀z∈Icc b (b+b),schrodinger L a z≤k L a^2+(M-k L a^2):=by
      intro z hz;have e:=m ⟨z,hz,rfl⟩;linarith
    exact hl.trans_le ((Rayleigh_bounds lp ap bp bp _ bound).1)
  · intro l hl
    let δ:ℝ:=(l-k L a^2)/2
    have dp:0<δ:=by unfold δ;linarith
    have ev:∀ᶠ z in atTop,schrodinger L a z<k L a^2+δ:=(tail_gap lp ap).eventually (eventually_lt_nhds (by linarith))
    obtain ⟨s,hs⟩:=eventually_atTop.mp ev
    have tend:Tendsto (fun b:ℝ=>12/b^2) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv,inv_pow] using ((tendsto_inv_atTop_zero : Tendsto (fun b:ℝ=>b⁻¹) atTop (𝓝 0)).pow 2).const_mul 12
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop s,tend.eventually (eventually_lt_nhds dp)] with b bp bs bt
    have bound:∀z∈Icc b (b+b),schrodinger L a z≤k L a^2+δ:=fun z hz=>(hs z (bs.trans hz.1)).le
    exact ((Rayleigh_bounds lp ap bp bp δ bound).2).trans_lt (by unfold δ at *;linarith)
#print axioms actual_trial_norm
#print axioms Rayleigh_bounds
#print axioms mass_gap_sharp
end AdS5CFT4.Moduli.RGWall.Disk.CB

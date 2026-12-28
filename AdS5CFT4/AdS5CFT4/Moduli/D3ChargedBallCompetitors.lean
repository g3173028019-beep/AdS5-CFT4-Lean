import AdS5CFT4.Moduli.D3ChargedBallProfile
/-! Actual positive finite-area nonradial graph comparison, using
the same Cartesian geometry and unit-sphere ray Jacobian checked for
the neutral thermal problem. The candidate class is a common finite
height slab with fixed cutoff. No global nonlinear RT minimizer
or exchange of the UV and small-size limits is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedBall
open HeatBall MeasureTheory Metric Set Filter
open scoped Interval Topology
def chargeRay {b ε:ℝ}(μ ν:ℝ)(P:CartesianBallGraph b ε)(ω:BallAngle):ℝ:=
    ∫r in (0:ℝ)..b,density μ ν r (P.z (r • (ω:BallSpace))) ‖P.grad (r • (ω:BallSpace))‖
def chargeTrial(μ ν b ε:ℝ):ℝ:=
    ∫r in (0:ℝ)..b,density μ ν r (hemisphereZ b ε r) (-(r/hemisphereZ b ε r))
def chargeMean {b ε:ℝ}(μ ν:ℝ)(P:CartesianBallGraph b ε):ℝ:=
    (∫ω:BallAngle,chargeRay μ ν P ω ∂ballAngularMeasure)/(4*Real.pi)
def chargedCompetitors(μ ν b ε δ M:ℝ):=
    {P:CartesianBallGraph b ε//inSlab δ M P ∧ Integrable (chargeRay μ ν P) ballAngularMeasure}
def infArea(μ ν b ε δ M:ℝ):ℝ:=
    sInf (Set.range (fun P:chargedCompetitors μ ν b ε δ M=>chargeMean μ ν P.val))
theorem physical_ray_lower {b ε δ M μ ν C:ℝ}(hb:0≤b)(m:0≤μ)(n:0≤ν)(small:μ+ν≤1)
    (Cp:0≤C)(he:∀r∈Icc 0 b,∀z∈Icc δ M,err r z≤C)(hs:μ*M^4≤1/2)
    (P:CartesianBallGraph b ε)(hP:inSlab δ M P)(ω:BallAngle):
    ballPrimitive (b/ε)+μ*P1 b ε+ν*P2 b ε≤(1+C*(μ+ν)^2)*chargeRay μ ν P ω:=by
  let Q:=rayProfile P ω
  have box(r:ℝ)(hr:r∈Icc 0 b):Q.z r∈Icc δ M:=hP _ (on_cutoff_ray ω hr)
  have pos(r:ℝ)(hr:r∈Icc 0 b):0<F μ ν (Q.z r):=
    lt_of_lt_of_le (by norm_num) (F_positive m n (Q.pos _ hr).le (box _ hr).2 hs)
  have h:=profile_lower hb Q m n small Cp (fun r hr=>he r hr _ (box r hr)) pos
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have c:=density_cont Q.hcont Q.hdcont Q.pos pos
  have gd:=(P.gradcont.comp (by fun_prop:ContinuousOn (fun r:ℝ=>r • (ω:BallSpace)) (Icc 0 b))
    (fun _=>on_cutoff_ray ω)).norm
  have g:=density_cont Q.hcont gd Q.pos pos
  rw [←uIcc_of_le hb] at c g
  apply intervalIntegral.integral_mono_on hb c.intervalIntegrable g.intervalIntegrable
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg r) (pow_nonneg (Q.pos r hr).le _))
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (pos r hr).le
  have h:=abs_real_inner_le_norm (P.grad (r • (ω:BallSpace))) (ω:BallSpace)
  rw [norm_eq_of_mem_sphere,mul_one] at h
  exact (sq_le_sq).mpr (by simpa [Q,rayProfile] using h)

theorem physical_mean_lower {b ε δ M μ ν C:ℝ}(hb:0≤b)(m:0≤μ)(n:0≤ν)(small:μ+ν≤1)
    (Cp:0≤C)(he:∀r∈Icc 0 b,∀z∈Icc δ M,err r z≤C)(hs:μ*M^4≤1/2)
    (P:chargedCompetitors μ ν b ε δ M):
    (ballPrimitive (b/ε)+μ*P1 b ε+ν*P2 b ε)/(1+C*(μ+ν)^2)≤chargeMean μ ν P.val:=by
  have h:=integral_mono (μ:=ballAngularMeasure)
    (integrable_const (ballPrimitive (b/ε)+μ*P1 b ε+ν*P2 b ε))
    (P.property.2.const_mul (1+C*(μ+ν)^2))
    (fun ω=>physical_ray_lower hb m n small Cp he hs _ P.property.1 ω)
  rw [integral_const,smul_eq_mul,ball_angular_area,integral_const_mul] at h
  unfold chargeMean
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [h]

theorem chargeRay_hemi {b ε:ℝ}(hb:0≤b)(hε:0<ε)(μ ν:ℝ)(ω:BallAngle):
    chargeRay μ ν (cartesianHemisphere hb hε) ω=chargeTrial μ ν b ε:=by
  unfold chargeRay chargeTrial
  apply intervalIntegral.integral_congr_Ioo_of_le hb
  intro r hr
  have hp:=hemisphere_pos hε (Ioo_subset_Icc_self hr)
  have hn:‖r • (ω:BallSpace)‖=r:=by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,norm_eq_of_mem_sphere]
  change density μ ν r (hemisphereZ b ε ‖r • (ω:BallSpace)‖)
    ‖(-(hemisphereZ b ε ‖r • (ω:BallSpace)‖)⁻¹) • (r • (ω:BallSpace))‖=_
  simp only [density,norm_smul,hn,Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hp,abs_of_pos hr.1,
    norm_eq_of_mem_sphere,mul_one,neg_sq]
  ring

theorem trial_competitor {b ε δ M:ℝ}(hb:0≤b)(hε:0<ε)(hδε:δ≤ε)(hRM:S b ε≤M)(μ ν:ℝ):
    ∃P:chargedCompetitors μ ν b ε δ M,chargeMean μ ν P.val=chargeTrial μ ν b ε:=by
  have e:chargeRay μ ν (cartesianHemisphere hb hε)=fun _=>chargeTrial μ ν b ε:=funext (chargeRay_hemi hb hε μ ν)
  have h:Integrable (chargeRay μ ν (cartesianHemisphere hb hε)) ballAngularMeasure:=by
    rw [e];exact integrable_const _
  have box:inSlab δ M (cartesianHemisphere hb hε):=by
    intro x hx
    have hn:‖x‖∈Icc 0 b:=⟨norm_nonneg _,by simpa [mem_closedBall] using hx⟩
    exact ⟨hδε.trans (hemisphere_id hε hn).2.1,(hemisphere_id hε hn).2.2.trans hRM⟩
  refine ⟨⟨cartesianHemisphere hb hε,box,h⟩,?_⟩
  change (∫ω:BallAngle,chargeRay μ ν (cartesianHemisphere hb hε) ω ∂ballAngularMeasure)/(4*Real.pi)=_
  rw [e,integral_const,ball_angular_area,smul_eq_mul]
  field_simp

#print axioms physical_mean_lower
#print axioms trial_competitor
end AdS5CFT4.Moduli.ChargedBall

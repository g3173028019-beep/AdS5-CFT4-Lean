import AdS5CFT4.Gauge.ThermalBallTrialCutoff
/-! Actual UV matching of the regulated trial. The common edge is
z=Rε, r=R√(1−ε²), not the parameter edge of the unshifted profile.
The angle integral uses the real S² surface measure. The cutoff
difference converges to the actual improper trial area at each small
fixed positive mass. No simultaneous mass/cutoff exchange is needed. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set Filter MeasureTheory
open scoped Topology
def cutIntegrand (m ε:ℝ):ℝ→ℝ:=(Ioi ε).indicator (cutExcess m ε)
def regulatedPolarExcess (m ε:ℝ):ℝ:=∫t:ℝ in Ioo ε 1,cutExcess m ε t
theorem cutIntegrand_measurable (m ε:ℝ):Measurable (cutIntegrand m ε):=by
  unfold cutIntegrand
  apply Measurable.indicator _ measurableSet_Ioi
  unfold cutExcess polarDensity angularWeight polarG ang massLoad cutTrial shape trialD shapeD
  fun_prop
theorem cutIntegrand_eq {m ε:ℝ} (he:0≤ε):
    (∫t:ℝ in Ioo 0 1,cutIntegrand m ε t)=regulatedPolarExcess m ε:=by
  unfold cutIntegrand regulatedPolarExcess
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have E:Ioi ε∩Ioo (0:ℝ) 1=Ioo ε 1:=by
    ext t;constructor
    · rintro ⟨H,K⟩;exact ⟨H,K.2⟩
    · intro H;exact ⟨H.1,⟨he.trans_lt H.1,H.2⟩⟩
  rw [E]
theorem cut_point_limit {m t:ℝ} (hm:0≤m) (mh:m≤1/2) (ht:t∈Ioo (0:ℝ) 1):
    Tendsto (fun ε:ℝ=>cutIntegrand m ε t) (𝓝[>] (0:ℝ)) (𝓝 (trialExcess m t)):=by
  have W:Continuous (fun ε:ℝ=>cutTrial m ε t):=by unfold cutTrial shape;fun_prop
  have C:Continuous (fun ε:ℝ=>massLoad m t (cutTrial m ε t)):=by
    unfold massLoad
    exact ((Real.continuous_exp.comp (W.const_mul 4)).const_mul m).mul_const (t^4)
  have V:cutTrial m 0 t=trial m t:=by simp [cutTrial,trial,shape]
  have P:1-massLoad m t (cutTrial m 0 t)≠0:=by
    rw [V]
    have E:= (load_le hm ht).2
    exact (show 0<1-massLoad m t (trial m t) by linarith).ne'
  have D:ContinuousAt (fun ε:ℝ=>massLoad m t (cutTrial m ε t)/(1-massLoad m t (cutTrial m ε t))) 0:=
    C.continuousAt.div (continuousAt_const.sub C.continuousAt) P
  have G:ContinuousAt (fun ε:ℝ=>cutG m ε t) 0:=by
    unfold cutG polarG
    exact continuousAt_const.add (continuousAt_const.mul D)
  have E:ContinuousAt (fun ε:ℝ=>cutExcess m ε t) 0:=by
    change ContinuousAt (fun ε:ℝ=>angularWeight t*sqrt (cutG m ε t)-angularWeight t) 0
    exact (continuousAt_const.mul G.sqrt).sub continuousAt_const
  have Z:cutExcess m 0 t=trialExcess m t:=by unfold cutExcess trialExcess;rw [V]
  have H:Tendsto (fun ε:ℝ=>cutExcess m ε t) (𝓝[>] (0:ℝ)) (𝓝 (trialExcess m t)):=by
    rw [←Z]
    exact E.tendsto.mono_left nhdsWithin_le_nhds
  apply H.congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.1)] with ε hε
  exact (Set.indicator_of_mem (show t∈Ioi ε from hε) (cutExcess m ε)).symm
theorem cut_integrand_majorant {m ε t:ℝ} (hm:0≤m) (mh:m≤1/2) (he:0≤ε) (ht:t∈Ioo (0:ℝ) 1):
    ‖cutIntegrand m ε t‖≤2*t:=by
  unfold cutIntegrand
  by_cases h:ε<t
  · rw [Set.indicator_of_mem h]
    exact cut_excess_majorant hm mh he h.le ht
  · rw [Set.indicator_of_notMem (show t∉Ioi ε from h),norm_zero]
    positivity [ht.1]
theorem regulated_polar_limit {m:ℝ} (hm:0<m) (mh:m≤1/2):
    Tendsto (regulatedPolarExcess m) (𝓝[>] (0:ℝ)) (𝓝 (trialAreaExcess m)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have I:Integrable (fun t:ℝ=>2*t) μ:=
    ((continuous_id.const_mul 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have near:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),0<ε:=self_mem_nhdsWithin
  have P:=tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=cutIntegrand m) (f:=trialExcess m) (fun t=>2*t)
    (Eventually.of_forall fun ε=>(cutIntegrand_measurable m ε).aestronglyMeasurable)
    (near.mono fun ε he=>by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
      exact cut_integrand_majorant hm.le mh (show 0<ε from he).le ht)
    I (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht;exact cut_point_limit hm.le mh ht)
  apply P.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact cutIntegrand_eq (show 0<ε from he).le
def physicalRegulatedDiff (L R m ε:ℝ):ℝ:=
  ∫ _ : AdS5CFT4.Moduli.BallAngle, (∫t:ℝ in Ioo ε 1,
     (sqrt (inducedGram L (m/R^4) (radialCoord R (cutTrial m ε) t) (depthCoord R (cutTrial m ε) t)
       (deriv (radialCoord R (cutTrial m ε)) t) (deriv (depthCoord R (cutTrial m ε)) t)).det-
      sqrt (inducedGram L 0 (radialCoord R (fun _=>0) t) (depthCoord R (fun _=>0) t)
       (deriv (radialCoord R (fun _=>0)) t) (deriv (depthCoord R (fun _=>0)) t)).det))
  ∂AdS5CFT4.Moduli.ballAngularMeasure
theorem actual_regulated_area {L R m ε:ℝ} (lp:0<L) (hp:0<R) (hm:0≤m) (mh:m≤1/2) (he:0<ε):
    physicalRegulatedDiff L R m ε=4*Real.pi*L^3*regulatedPolarExcess m ε:=by
  unfold physicalRegulatedDiff regulatedPolarExcess
  rw [integral_const,AdS5CFT4.Moduli.ball_angular_area,smul_eq_mul,mul_assoc (4*Real.pi)]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0:t∈Ioo (0:ℝ) 1:=⟨he.trans ht.1,ht.2⟩
  have E:=cutLoad_bound hm he.le ht.1.le ht0
  have t4:t^4≤1:=by simpa using pow_le_pow_left₀ ht0.1.le ht0.2.le 4
  have F:massLoad m t (cutTrial m ε t)<1:=by linarith [E.2,mul_le_mul_of_nonneg_left t4 hm]
  dsimp only
  rw [actual_polar_density lp hp hm ht0 (cutTrial_jet m ε t) F]
  have G:massLoad 0 t ((fun _ :ℝ=>0) t)<1:=by simp [massLoad]
  have D0:HasDerivAt (fun _:ℝ=>0) (0:ℝ) t:=hasDerivAt_const t 0
  have C:=actual_polar_density lp hp (m:=0) le_rfl ht0 D0 G
  simp only [zero_div] at C
  rw [C]
  unfold cutExcess polarDensity polarG massLoad
  simp
  ring
theorem actual_physical_cutoff_limit {L R m:ℝ} (lp:0<L) (hp:0<R) (hm:0<m) (mh:m≤1/2):
    Tendsto (physicalRegulatedDiff L R m) (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi*L^3*trialAreaExcess m)):=by
  apply ((regulated_polar_limit hm mh).const_mul (4*Real.pi*L^3)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (actual_regulated_area lp hp hm.le mh hε).symm
#print axioms actual_regulated_area
#print axioms actual_physical_cutoff_limit
end AdS5CFT4.Gauge.ThermalBall

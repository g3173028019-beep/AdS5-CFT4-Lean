import AdS5CFT4.Gauge.AxionPlasmaAnomalyNormalize
/-! The actual radial cutoff log coefficient, not merely a formal
integrand coefficient. A continuous tail with finite limit has
the same Cesaro integral limit. Since ρ=−log u in AdS units,
this gives the power-subtracted integrated log divergence.
Holographic trace convention and any additional sublinear
local counterterm remainder are kept explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Set Filter MeasureTheory AdS5CFT4.Gauge.MagneticHot
open scoped Topology Interval
theorem positive_interval {F:ℝ→ℝ}(C:ContinuousOn F (Ioi 0)){a b:ℝ}(ap:0<a)(bp:0<b):
    IntervalIntegrable F volume a b:=by
  have T:ContinuousOn F (uIcc a b):=C.mono (fun x hx=>(lt_min ap bp).trans_le hx.1)
  exact T.intervalIntegrable
theorem average_upper {F:ℝ→ℝ}{c b:ℝ}(C:ContinuousOn F (Ioi 0))(H:Tendsto F atTop (𝓝 c))(B:c<b):
    ∀ᶠ r in atTop,(∫t in (1:ℝ)..r,F t)/r<b:=by
  let d:ℝ:=(b+c)/2
  have cd:c<d:=by dsimp [d];linarith
  have db:d<b:=by dsimp [d];linarith
  obtain ⟨a,A⟩:=eventually_atTop.mp ((H.eventually (gt_mem_nhds cd)).mono fun r h=>h.le)
  let R:=max 1 a
  have R1:1≤R:=le_max_left _ _
  have Rp:0<R:=zero_lt_one.trans_le R1
  let K:=∫t in (1:ℝ)..R,F t
  have T0:Tendsto (fun r=> (K-d*R)/r+d) atTop (𝓝 d):=by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_id (α:=ℝ))).add_const d
  have E:Tendsto (fun r=>(K+d*(r-R))/r) atTop (𝓝 d):=by
    apply T0.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne'];ring
  filter_upwards [E.eventually (gt_mem_nhds db),eventually_ge_atTop R] with r U rr
  have rp:0<r:=Rp.trans_le rr
  have I:=positive_interval C Rp rp
  have J:IntervalIntegrable (fun _ :ℝ=>d) volume R r:=intervalIntegrable_const
  have M:=intervalIntegral.integral_mono_on rr I J (fun t ht=>A t ((le_max_right 1 a).trans ht.1))
  rw [intervalIntegral.integral_const,smul_eq_mul] at M
  have W: (∫t in (1:ℝ)..r,F t) = K+∫t in R..r,F t:=by
    unfold K
    exact (intervalIntegral.integral_add_adjacent_intervals (positive_interval C zero_lt_one Rp) I).symm
  rw [W]
  apply (div_le_div_of_nonneg_right _ rp.le).trans_lt U
  nlinarith only [M]
theorem actual_average {F:ℝ→ℝ}{c:ℝ}(C:ContinuousOn F (Ioi 0))(H:Tendsto F atTop (𝓝 c)):
    Tendsto (fun r=>(∫t in (1:ℝ)..r,F t)/r) atTop (𝓝 c):=by
  apply tendsto_order.2
  constructor
  · intro b B
    have E:=average_upper C.neg H.neg (show -c< -b by linarith)
    filter_upwards [E] with r R
    change (∫t in (1:ℝ)..r, -F t)/r< -b at R
    rw [intervalIntegral.integral_neg,neg_div] at R
    linarith
  · intro b B
    exact average_upper C H B
def subtractedAction(G a:ℝ)(m:Warp)(φ:ℝ→ℝ)(R:ℝ):ℝ:=
    ∫r in (1:ℝ)..R,(onShellBulk m φ a r+8*exp (4*r)+8*(a^2/24)*exp (2*r))/(16*Real.pi*G)
theorem actual_cutoff_log {G a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C):
    Tendsto (fun R=>subtractedAction G a m φ R/R) atTop (𝓝 (logAnomaly G a)):=by
  have H:=physical_log_density (G:=G) h J S V
  have C0:ContinuousOn (fun r=>(onShellBulk m φ a r+8*exp (4*r)+8*(a^2/24)*exp (2*r))/(16*Real.pi*G)) (Ioi 0):=by
    intro r rp
    change 0<r at rp
    have P:ContinuousAt (fun r=>(-8*volume4 m r+8*exp (4*r)+8*(a^2/24)*exp (2*r))/(16*Real.pi*G)) r:=by
      have W:ContinuousAt (volume4 m) r:=(actual_volume_jet h.reg rp).continuousAt
      fun_prop
    have E:(fun s=>(onShellBulk m φ a s+8*exp (4*s)+8*(a^2/24)*exp (2*s))/(16*Real.pi*G))=ᶠ[𝓝 r]
        (fun s=>(-8*volume4 m s+8*exp (4*s)+8*(a^2/24)*exp (2*s))/(16*Real.pi*G)):=by
      filter_upwards [eventually_gt_nhds rp] with s sp
      rw [actual_bulk_action_density h sp]
    exact (P.congr_of_eventuallyEq E).continuousWithinAt
  exact actual_average C0 H
theorem log_coefficient_with_local {G a f:ℝ}{m:Warp}{φ:ℝ→ℝ}{A B C:UVTriple}
    (h:OnShell 1 m φ a)(J:LeadingJets m φ A f)(S:SecondJets m B C)(V:LogVolumeJet m A B C)
    (CT:ℝ→ℝ)(Hct:Tendsto (fun R=>CT R/R) atTop (𝓝 0)):
    Tendsto (fun R=>(subtractedAction G a m φ R+CT R)/R) atTop (𝓝 (logAnomaly G a)):=
  sublinear_cutoff_invariance _ _ _ (actual_cutoff_log h J S V) Hct
#print axioms actual_average
#print axioms actual_cutoff_log
#print axioms log_coefficient_with_local
end AdS5CFT4.Gauge.AxionPlasma

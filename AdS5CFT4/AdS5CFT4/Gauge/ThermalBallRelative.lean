import AdS5CFT4.Gauge.ThermalBallCutoffLimit
import AdS5CFT4.Gauge.ThermalBallCenter
import AdS5CFT4.Gauge.ThermalBallJacobi
import AdS5CFT4.Moduli.D3Newton
/-! Physical positive relative-entropy lower coefficient for the
thermal/quench-final ball. The vacuum modular energy for homogeneous
m=μR⁴ is πL³ m/(10G), the original independently evaluated 4d ball
kernel with the Brown–York energy (D3ThermalEntanglement). The actual
matched-cutoff trial supplies an upper bound on any RT minimum that
contains it. We keep that variational upper bound and existence of a
renormalized area limit explicit; do not assert full nonlinear ball
minimizer existence or exact relative entropy coefficient globally. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set Filter
open scoped Topology
def modularExcess (L G m:ℝ):ℝ:=Real.pi*L^3/G*(m/10)
def physicalTrialEntropy (L G m:ℝ):ℝ:=Real.pi*L^3/G*trialAreaExcess m
theorem trial_entropy_cutoff_limit {L G R m:ℝ} (lp:0<L) (gp:0<G) (rp:0<R) (hm:0<m) (mh:m≤1/2):
    Tendsto (fun ε=>physicalRegulatedDiff L R m ε/(4*G)) (𝓝[>] (0:ℝ)) (𝓝 (physicalTrialEntropy L G m)):=by
  have H:4*Real.pi*L^3*trialAreaExcess m/(4*G)=physicalTrialEntropy L G m:=by unfold physicalTrialEntropy;ring
  simpa only [H] using (actual_physical_cutoff_limit lp rp hm mh).div_const (4*G)
theorem actual_trial_relative_coefficient (L G:ℝ):
    Tendsto (fun m:ℝ=>(modularExcess L G m-physicalTrialEntropy L G m)/m^2)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*L^3/(525*G))):=by
  have E:Real.pi*L^3/G*(1/525:ℝ)=Real.pi*L^3/(525*G):=by ring
  have H:=(trial_relative_entropy_lower_coefficient.const_mul (Real.pi*L^3/G))
  rw [E] at H
  apply H.congr'
  filter_upwards with m
  unfold modularExcess physicalTrialEntropy
  ring
theorem RT_relative_lower {L G R:ℝ} (lp:0<L) (gp:0<G) (rp:0<R)
    {regulated:ℝ→ℝ→ℝ} {S:ℝ→ℝ}
    (upper:∀ᶠ m in 𝓝[>] (0:ℝ),∀ᶠ ε in 𝓝[>] (0:ℝ),
      regulated m ε≤physicalRegulatedDiff L R m ε/(4*G))
    (UV:∀ᶠ m in 𝓝[>] (0:ℝ),Tendsto (regulated m) (𝓝[>] (0:ℝ)) (𝓝 (S m)))
    {c:ℝ} (hc:c<Real.pi*L^3/(525*G)):
    ∀ᶠ m in 𝓝[>] (0:ℝ),c<(modularExcess L G m-S m)/m^2:=by
  have trial:∀ᶠ m in 𝓝[>] (0:ℝ),c<(modularExcess L G m-physicalTrialEntropy L G m)/m^2:=
    (actual_trial_relative_coefficient L G).eventually (Ioi_mem_nhds hc)
  filter_upwards [upper,UV,trial,self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with m H A B (hm:0<m) mh
  have E:S m≤physicalTrialEntropy L G m:=
    le_of_tendsto_of_tendsto A (trial_entropy_cutoff_limit lp gp rp hm mh.le) H
  have V:(modularExcess L G m-physicalTrialEntropy L G m)/m^2≤
      (modularExcess L G m-S m)/m^2:=div_le_div_of_nonneg_right (sub_le_sub_left E _) (sq_nonneg _)
  exact B.trans_le V
theorem D3_relative_lower {gs α L G10 G5 R r:ℝ} (hg:0<gs) (ha:0<α) (lp:0<L)
    (h10:0<G10) (gp:0<G5) (rp:0<R) (hr:0<r) (N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)
    {regulated:ℝ→ℝ→ℝ} {S:ℝ→ℝ}
    (upper:∀ᶠ m in 𝓝[>] (0:ℝ),∀ᶠ ε in 𝓝[>] (0:ℝ),
      regulated m ε≤physicalRegulatedDiff L R m ε/(4*G5))
    (UV:∀ᶠ m in 𝓝[>] (0:ℝ),Tendsto (regulated m) (𝓝[>] (0:ℝ)) (𝓝 (S m)))
    {c:ℝ} (hc:c<2*(N:ℝ)^2/525):
    ∀ᶠ m in 𝓝[>] (0:ℝ),c<(modularExcess L G5 m-S m)/m^2:=by
  have H:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha lp h10 gp hr N flux iib red
  have E:Real.pi*L^3/(525*G5)=2*(N:ℝ)^2/525:=by
    calc _=(8/525)*(Real.pi*L^3/(8*G5)):=by ring
         _=_:=by rw [H];ring
  exact RT_relative_lower lp gp rp upper UV (E.symm ▸ hc)
#print axioms D3_relative_lower
#print axioms actual_trial_relative_coefficient
#print axioms RT_relative_lower
end AdS5CFT4.Gauge.ThermalBall

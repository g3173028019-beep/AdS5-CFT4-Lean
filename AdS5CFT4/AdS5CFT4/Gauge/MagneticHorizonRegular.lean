import AdS5CFT4.Gauge.MagneticHorizonRemovable
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Nondegenerate ingoing EF chart and the genuine shear horizon jet
For R=r², g_vR=n/(2r)→κ/2≠0 and the (v,R) block determinant tends
to −κ²/4. The shear field in this chart has a derived finite one-sided
radial derivative, not merely regularity in the degenerate proper radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.HorizonMass
open MagneticHot Compact Complex Set Filter Real
open scoped Topology
def regularMode (C:Coeff) (s:ℂ) (R:ℝ):=amplitude C s (sqrt R)
def cross (m:Warp) (R:ℝ):=m.n (sqrt R)/(2*sqrt R)
theorem root0:Tendsto sqrt (𝓝[>] 0) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · simpa using (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with R hR;exact sqrt_pos.mpr hR
theorem metric_cross {m:Warp} (H:Horizon m):Tendsto (cross m) (𝓝[>] 0) (𝓝 (deriv m.n 0/2)) ∧ deriv m.n 0/2≠0:=by
  refine ⟨?_,by have:=H.positive.2.2;positivity⟩
  apply (((lapse_limit H).comp root0).div_const 2).congr';filter_upwards with R
  change m.n (sqrt R)/sqrt R/2=m.n (sqrt R)/(2*sqrt R);ring
theorem rootD (C:Coeff) (s:ℂ) {R:ℝ} (p:0<R):
    HasDerivAt (regularMode C s) (deriv (amplitude C s) (sqrt R)/(2*(sqrt R:ℂ))) R:=by
  apply (((amplitudeD C s (sqrt R)).differentiableAt.hasDerivAt).scomp R (Real.hasDerivAt_sqrt p.ne')).congr_deriv
  rw [Complex.real_smul];push_cast;ring
theorem physical_horizon_jet {m:Warp} {B ω:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel)
    (small:Near (coeff bg H u c) (freq ω)):let C:=coeff bg H u c;let s:=freq ω
    let a:=correction m c B s/(2*((deriv m.n (0:ℝ):ℝ):ℂ)*k c m 0)
    regularMode C s 0=1 ∧ HasDerivWithinAt (regularMode C s) a (Ici 0) 0 ∧
    Tendsto (deriv (regularMode C s)) (𝓝[>] 0) (𝓝 a):=by
  intro C s a
  have e:=((radial_ef_jet bg H u c small).comp root0).div_const 2
  have D:Tendsto (deriv (regularMode C s)) (𝓝[>] 0) (𝓝 a):=by
    have val:correction m c B s/(((deriv m.n (0:ℝ):ℝ):ℂ)*k c m 0)/2=a:=by unfold a;ring
    rw [val] at e;apply e.congr';filter_upwards [self_mem_nhdsWithin] with R (p:0<R)
    rw [(rootD C s p).deriv];change deriv (amplitude C s) (sqrt R)/(sqrt R:ℂ)/2=_;ring
  refine ⟨by simp [regularMode,amplitude,chart,mode_hor],?_,D⟩
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 0) (fun R hR=>(rootD C s hR).differentiableAt.differentiableWithinAt) _ self_mem_nhdsWithin D
  exact ((amplitudeD C s _).continuousAt.comp continuous_sqrt.continuousAt).continuousWithinAt
#print axioms metric_cross
#print axioms physical_horizon_jet
end AdS5CFT4.Gauge.MagneticShear.HorizonMass

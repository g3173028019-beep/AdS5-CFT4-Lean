import AdS5CFT4.Moduli.D3BallGraph
import AdS5CFT4.Moduli.D3BallLog

/-! The explicit hemisphere saturates the bound even in the larger
nonrotational class. This identifies the cutoff functional used for
the universal logarithm with a true minimum over all positive
finite-area C¹ Cartesian graphs, not over all immersions/HRT surfaces. -/
noncomputable section
namespace AdS5CFT4.Moduli
open MeasureTheory Metric Set Filter
open scoped Interval Topology

private theorem norm_in_profile {b : ℝ} {x : BallSpace} (hx : x∈closedBall 0 b) : ‖x‖∈Icc 0 b :=
  ⟨norm_nonneg _,by simpa [mem_closedBall] using hx⟩

def cartesianHemisphere {b ε : ℝ} (hb : 0≤b) (hε : 0<ε) : CartesianBallGraph b ε where
  z := fun x ↦ hemisphereZ b ε ‖x‖
  grad := fun x ↦ (-(hemisphereZ b ε ‖x‖)⁻¹) • x
  zcont := by unfold hemisphereZ; fun_prop
  gradcont := by
    have h : ContinuousOn (fun x : BallSpace ↦ -(hemisphereZ b ε ‖x‖)⁻¹) (closedBall 0 b) :=
      ((show ContinuousOn (fun x : BallSpace ↦ hemisphereZ b ε ‖x‖) (closedBall 0 b) by
        unfold hemisphereZ; fun_prop).inv₀ (fun x hx ↦ (hemisphere_pos hε (norm_in_profile hx)).ne')).neg
    exact h.smul continuousOn_id
  dz x hx := by
    have hp := hemisphere_pos hε (norm_in_profile hx)
    have h := ((hasFDerivAt_const (b^2+ε^2) x).sub
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt (Real.sqrt_pos.mp hp).ne'
    apply h.congr_fderiv
    ext w
    simp [hemisphereZ,innerSL_apply_apply,real_inner_smul_left,two_smul]
    ring
  pos x hx := hemisphere_pos hε (norm_in_profile hx)
  edge ω := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,norm_eq_of_mem_sphere,
    hemisphereZ,Real.sqrt_sq hε.le]

theorem fullRay_hemisphere {b ε : ℝ} (hb : 0≤b) (hε : 0<ε) (ω : BallAngle) :
    fullRay (cartesianHemisphere hb hε) ω = ballPrimitive (b/ε) := by
  rw [← cal_int hb (hemisphereProfile (b:=b) hε),fullRay]
  apply intervalIntegral.integral_congr_Ioo_of_le hb
  intro r hr
  dsimp only
  change _ = calibrationDensity r (hemisphereZ b ε r) (-(r/hemisphereZ b ε r))
  rw [calibrated_hemisphere]
  have hp := hemisphere_pos hε (Ioo_subset_Icc_self hr)
  have hn : ‖r • (ω:BallSpace)‖ = r := by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,norm_eq_of_mem_sphere]
  change graphDensity r (hemisphereZ b ε ‖r • (ω:BallSpace)‖)
    ‖(-(hemisphereZ b ε ‖r • (ω:BallSpace)‖)⁻¹) • (r • (ω:BallSpace))‖ =
    graphDensity r (hemisphereZ b ε r) (-(r/hemisphereZ b ε r))
  simp only [norm_smul,hn,Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hp,
    abs_of_pos hr.1,norm_eq_of_mem_sphere,mul_one,graphDensity,neg_sq]
  ring

abbrev FiniteBallGraph (b ε : ℝ) := {P : CartesianBallGraph b ε //
  Integrable (fullRay P) ballAngularMeasure}

theorem RT_ball_attained_graph_minimum {b ε L : ℝ} (hb : 0≤b) (hε : 0<ε) (hL : 0<L) :
    IsLeast (Set.range (fun P : FiniteBallGraph b ε ↦ cartesianArea L P.val))
      ((4*Real.pi*L^3)*ballPrimitive (b/ε)) := by
  have e : fullRay (cartesianHemisphere hb hε) = fun _ ↦ ballPrimitive (b/ε) :=
    funext (fullRay_hemisphere hb hε)
  have hi : Integrable (fullRay (cartesianHemisphere hb hε)) ballAngularMeasure := by
    rw [e]; exact integrable_const _
  refine ⟨⟨⟨cartesianHemisphere hb hε,hi⟩,?_⟩,?_⟩
  · change cartesianArea L (cartesianHemisphere hb hε) = _
    simp only [cartesianArea,e,integral_const,ball_angular_area,smul_eq_mul]
    ring
  · rintro _ ⟨P,rfl⟩
    exact nonradial_ball_bound hb hL P.val P.property

/-- Equality of the full Cartesian cutoff infimum and the already
integrated radial observable, hence the same regulator limit. -/
def RTcartesianCutoff (L G5 R t : ℝ) : ℝ := sInf (Set.range
  (fun P : FiniteBallGraph (R*Real.sqrt (1-t^2)) (R*t) ↦ cartesianArea L P.val))/(4*G5)

theorem RTcartesian_eq_radial {L G5 R t : ℝ} (hL : 0<L) (hR : 0<R) (ht : 0<t) :
    RTcartesianCutoff L G5 R t = RTballCutoff L G5 R t := by
  have hb := mul_nonneg hR.le (Real.sqrt_nonneg (1-t^2))
  have hε := mul_pos hR ht
  rw [RTcartesianCutoff,RTballCutoff,(RT_ball_attained_graph_minimum hb hε hL).csInf_eq,
    (RT_ball_attained_radial_minimum hb hε hL).csInf_eq]

theorem D3_RTcartesian_log_charge {gs α L G10 G5 R r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hR : 0<R) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*Real.pi)^4*α^2*N)
    (iib : 16*Real.pi*G10 = (2*Real.pi)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5) :
    Tendsto (fun t : ℝ ↦ RTcartesianCutoff L G5 R t - (N:ℝ)^2/t^2 - (N:ℝ)^2*Real.log t)
      (𝓝[>] 0) (𝓝 (-(N:ℝ)^2*(1/2+Real.log 2))) := by
  apply (D3_RTball_log_charge hg hα hL h10 h5 hR hr N quantized iib reduced).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [RTcartesian_eq_radial hL hR ht]

#print axioms RT_ball_attained_graph_minimum
#print axioms D3_RTcartesian_log_charge
end AdS5CFT4.Moduli

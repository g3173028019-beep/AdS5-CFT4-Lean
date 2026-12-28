import AdS5CFT4.Moduli.D3HeatedProfile

/-! All positive finite-area Cartesian graphs, not only radial perturbations.
The zero-heat hemisphere is the explicit common upper comparison. -/
noncomputable section
namespace AdS5CFT4.Moduli.HeatBall
open MeasureTheory Metric Set Filter
open scoped Interval Topology

def heatRay {b ε : ℝ} (μ : ℝ) (P : CartesianBallGraph b ε) (ω : BallAngle) :=
  ∫ r in (0:ℝ)..b, heatDensity μ r (P.z (r • (ω:BallSpace))) ‖P.grad (r • (ω:BallSpace))‖

def rayTrial (μ b ε : ℝ) := ∫ r in (0:ℝ)..b, heatDensity μ r (hemisphereZ b ε r) (-(r/hemisphereZ b ε r))

def inSlab {b ε : ℝ} (δ M : ℝ) (P : CartesianBallGraph b ε) :=
  ∀ x∈closedBall 0 b, P.z x ∈ Icc δ M

def meanHeat {b ε : ℝ} (μ : ℝ) (P : CartesianBallGraph b ε) :=
  (∫ ω : BallAngle, heatRay μ P ω ∂ballAngularMeasure)/(4*Real.pi)

def competitors (μ b ε δ M : ℝ) :=
  {P : CartesianBallGraph b ε // inSlab δ M P ∧ Integrable (heatRay μ P) ballAngularMeasure}

def heatInf (μ b ε δ M : ℝ) := sInf (Set.range (fun P : competitors μ b ε δ M ↦ meanHeat μ P.val))

theorem outside {μ z M : ℝ} (hμ : 0≤μ) (hz : 0≤z) (hzM : z≤M) (hs : μ*M^4≤1/2) :
    0<1-μ*z^4 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzM 4) hμ
  linarith

theorem heatRay_lower {b ε δ M μ C : ℝ} (hb : 0≤b) (hμ : 0≤μ) (hC : 0≤C)
    (herr : ∀r∈Icc 0 b, ∀z∈Icc δ M, errCoeff r z ≤ C) (hs : μ*M^4≤1/2)
    (P : CartesianBallGraph b ε) (hP : inSlab δ M P) (ω : BallAngle) :
    ballPrimitive (b/ε)+μ*P1 b ε ≤ (1+C*μ^2)*heatRay μ P ω := by
  let Q := rayProfile P ω
  have box (r : ℝ) (hr : r∈Icc 0 b) : Q.z r∈Icc δ M := hP _ (on_cutoff_ray ω hr)
  have pos (r : ℝ) (hr : r∈Icc 0 b) : 0<1-μ*(Q.z r)^4 := outside hμ (Q.pos _ hr).le (box _ hr).2 hs
  have h := heat_integral_lower hb Q hμ hC (fun r hr ↦ herr r hr _ (box r hr)) pos
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have c := heat_cont Q.hcont Q.hdcont Q.pos pos
  have gd := (P.gradcont.comp (by fun_prop : ContinuousOn (fun r : ℝ ↦ r • (ω:BallSpace)) (Icc 0 b))
    (fun _ ↦ on_cutoff_ray ω)).norm
  have g := heat_cont Q.hcont gd Q.pos pos
  rw [← uIcc_of_le hb] at c g
  apply intervalIntegral.integral_mono_on hb c.intervalIntegrable g.intervalIntegrable
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg r) (pow_nonneg (Q.pos r hr).le _))
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (pos r hr).le
  have h := abs_real_inner_le_norm (P.grad (r • (ω:BallSpace))) (ω:BallSpace)
  rw [norm_eq_of_mem_sphere,mul_one] at h
  exact (sq_le_sq).mpr (by simpa [Q,rayProfile] using h)

theorem heat_mean_lower {b ε δ M μ C : ℝ} (hb : 0≤b) (hμ : 0≤μ) (hC : 0≤C)
    (herr : ∀r∈Icc 0 b, ∀z∈Icc δ M, errCoeff r z ≤ C) (hs : μ*M^4≤1/2)
    (P : competitors μ b ε δ M) :
    (ballPrimitive (b/ε)+μ*P1 b ε)/(1+C*μ^2) ≤ meanHeat μ P.val := by
  have h := integral_mono (μ:=ballAngularMeasure) (integrable_const (ballPrimitive (b/ε)+μ*P1 b ε))
    (P.property.2.const_mul (1+C*μ^2)) (fun ω ↦ heatRay_lower hb hμ hC herr hs _ P.property.1 ω)
  rw [integral_const,smul_eq_mul,ball_angular_area,integral_const_mul] at h
  unfold meanHeat
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [h]

theorem heatRay_hemi {b ε : ℝ} (hb : 0≤b) (hε : 0<ε) (μ : ℝ) (ω : BallAngle) :
    heatRay μ (cartesianHemisphere hb hε) ω = rayTrial μ b ε := by
  unfold heatRay rayTrial
  apply intervalIntegral.integral_congr_Ioo_of_le hb
  intro r hr
  have hp := hemisphere_pos hε (Ioo_subset_Icc_self hr)
  have hn : ‖r • (ω:BallSpace)‖ = r := by simp [norm_smul,Real.norm_eq_abs,
    abs_of_pos hr.1,norm_eq_of_mem_sphere]
  change heatDensity μ r (hemisphereZ b ε ‖r • (ω:BallSpace)‖)
    ‖(-(hemisphereZ b ε ‖r • (ω:BallSpace)‖)⁻¹) • (r • (ω:BallSpace))‖ = _
  simp only [heatDensity,norm_smul,hn,Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hp,
    abs_of_pos hr.1,norm_eq_of_mem_sphere,mul_one,neg_sq]
  ring

theorem trial_competitor {b ε δ M : ℝ} (hb : 0≤b) (hε : 0<ε) (hδε : δ≤ε) (hRM : S b ε≤M) (μ : ℝ) :
    ∃ P : competitors μ b ε δ M, meanHeat μ P.val = rayTrial μ b ε := by
  have e : heatRay μ (cartesianHemisphere hb hε) = fun _ ↦ rayTrial μ b ε := funext (heatRay_hemi hb hε μ)
  have hi : Integrable (heatRay μ (cartesianHemisphere hb hε)) ballAngularMeasure := by
    rw [e]; exact integrable_const _
  have box : inSlab δ M (cartesianHemisphere hb hε) := by
    intro x hx
    have hn : ‖x‖∈Icc 0 b := ⟨norm_nonneg _,by simpa [mem_closedBall] using hx⟩
    exact ⟨hδε.trans (hemisphere_id hε hn).2.1, (hemisphere_id hε hn).2.2.trans hRM⟩
  refine ⟨⟨cartesianHemisphere hb hε,box,hi⟩,?_⟩
  change (∫ ω : BallAngle, heatRay μ (cartesianHemisphere hb hε) ω ∂ballAngularMeasure)/(4*Real.pi)=_
  rw [e,integral_const,ball_angular_area,smul_eq_mul]
  field_simp

#print axioms heat_mean_lower
end AdS5CFT4.Moduli.HeatBall

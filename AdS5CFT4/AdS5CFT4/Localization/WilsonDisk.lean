import AdS5CFT4.Localization.StrongCoupling
import AdS4CFT3.AnnularRTDisconnectedCaps
import AdS4CFT3.AnnularRTAngularArea

/-! # One string-side bridge: the actual Euclidean AdS₅ circular worldsheet
The conformal radius is one in the metric; the physical action restores
ℓ²/(2πα′). The old H³ radial cap geometry is reused only after checking the
isometric coordinate-plane embedding and the induced tangents in EAdS₅.
The compact S⁵ position is held fixed. -/
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.WilsonDisk
open AdS4CFT3.AnnularRT

abbrev Point := Fin 5 → ℝ
/-- x₁,x₂,x₃,x₄,z coordinates. The geometric patch is p 4 > 0. -/
def metric (p u v : Point) : ℝ := (∑ i, u i*v i)/(p 4)^2
def areaElement (p u v : Point) : ℝ := √(metric p u u*metric p v v-(metric p u v)^2)

def embed (p : UpperCoord) : Point := ![p.x,p.y,0,0,p.z]

theorem embedded_metric (p u v : UpperCoord) :
    metric (embed p) (embed u) (embed v) = hyperMetric p u v := by
  simp [metric,embed,hyperMetric,dot3,Fin.sum_univ_succ]
  ring

theorem embedded_area (p u v : UpperCoord) :
    areaElement (embed p) (embed u) (embed v) = areaGram p u v := by
  simp only [areaElement,embedded_metric,areaGram]

/-- Real circle-capping profile r=√(R²−z²), actual surface in the five-coordinate patch. -/
def body (R z θ : ℝ) := embed (cylindricalPoint (hemisphereR R z) z θ)
def tangentZ (R z θ : ℝ) := embed (spinTangent (hemisphereR R z) θ (deriv (hemisphereR R) z) 1 0)
def tangentAngle (R z θ : ℝ) := embed (spinTangent (hemisphereR R z) θ 0 0 1)

theorem radial_tangent {R z : ℝ} (hz : z∈Ioo (0:ℝ) R) (θ : ℝ) (i : Fin 5) :
    HasDerivAt (fun x ↦ body R x θ i) (tangentZ R z θ i) z := by
  have h := hemisphereR_deriv hz
  rw [tangentZ,h.deriv]
  fin_cases i <;> simp [body,embed,cylindricalPoint,spinTangent]
  · exact h.mul_const (cos θ)
  · exact h.mul_const (sin θ)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_id _

theorem angle_tangent (R z θ : ℝ) (i : Fin 5) :
    HasDerivAt (fun a ↦ body R z a i) (tangentAngle R z θ i) θ := by
  fin_cases i <;> simp [body,tangentAngle,embed,cylindricalPoint,spinTangent]
  · simpa using (Real.hasDerivAt_cos θ).const_mul (hemisphereR R z)
  · exact (Real.hasDerivAt_sin θ).const_mul (hemisphereR R z)
  all_goals exact hasDerivAt_const _ _

theorem tangent_dot (r z θ v w k p q j : ℝ) :
    metric (embed (cylindricalPoint r z θ)) (embed (spinTangent r θ v w k))
      (embed (spinTangent r θ p q j)) = (v*p+r^2*k*j+w*q)/z^2 := by
  rw [embedded_metric,hyperMetric,spinning_inner];rfl

theorem induced_density (R z θ : ℝ) :
    areaElement (body R z θ) (tangentZ R z θ) (tangentAngle R z θ) = hemisphereArea R z := by
  simp only [areaElement,body,tangentZ,tangentAngle,tangent_dot,mul_zero,
    mul_one,add_zero,zero_add,zero_div,zero_pow (by norm_num : 2 ≠ 0),sub_zero]
  unfold hemisphereArea physicalArea
  have hr : 0 ≤ hemisphereR R z := sqrt_nonneg _
  have hs : 0 ≤ (deriv (hemisphereR R) z)^2 + 1^2 := by positivity
  rw [← Real.sqrt_sq (mul_nonneg (div_nonneg hr (sq_nonneg _)) (sqrt_nonneg _))]
  congr 1
  rw [mul_pow, Real.sq_sqrt hs]; ring

def cutoffArea (R ε : ℝ) : ℝ :=
  ∫ z in ε..R, ∫ θ in (0:ℝ)..(2*π), areaElement (body R z θ) (tangentZ R z θ) (tangentAngle R z θ)

def properPerimeter (R ε : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..(2*π), √(metric (body R ε θ) (tangentAngle R ε θ) (tangentAngle R ε θ))

theorem cutoff_area_exact {R ε : ℝ} (hε : 0<ε) (hle : ε≤R) :
    cutoffArea R ε = 2*π*(R/ε-1) := by
  unfold cutoffArea
  simp only [induced_density,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [intervalIntegral.integral_const_mul,hemisphere_regulated hε hle]

theorem proper_perimeter_exact {R ε : ℝ} (hε : 0<ε) :
    properPerimeter R ε = 2*π*(hemisphereR R ε/ε) := by
  simp only [properPerimeter,body,tangentAngle,tangent_dot,mul_zero,mul_one,add_zero,
    zero_add,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  congr 1
  rw [← div_pow]
  exact Real.sqrt_sq (div_nonneg (show 0 ≤ hemisphereR R ε from sqrt_nonneg _) hε.le)

/-- Area minus the *proper length of the curve at the same cutoff*. -/
def renArea (R ε : ℝ) : ℝ := cutoffArea R ε-properPerimeter R ε

theorem renArea_exact {R ε : ℝ} (hε : 0<ε) (hle : ε≤R) :
    renArea R ε = 2*π*(ε/(R+hemisphereR R ε)-1) := by
  have hR : 0<R := hε.trans_le hle
  have hs : (hemisphereR R ε)^2=R^2-ε^2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hR.le hε.le)])
  have hp : R+hemisphereR R ε≠0 := (add_pos_of_pos_of_nonneg hR (sqrt_nonneg _)).ne'
  rw [renArea,cutoff_area_exact hε hle,proper_perimeter_exact hε]
  have h : R/ε - hemisphereR R ε/ε = ε/(R+hemisphereR R ε) := by
    field_simp; nlinarith only [hs]
  linear_combination (2*π)*h

/-- The finite threshold calculation implies the UV limit for every boundary radius. -/
theorem renArea_limit {R : ℝ} (hR : 0<R) :
    Tendsto (renArea R) (𝓝[>] (0:ℝ)) (𝓝 (-2*π)) := by
  have H : ContinuousAt (fun ε : ℝ ↦ 2*π*(ε/(R+hemisphereR R ε)-1)) 0 := by
    unfold hemisphereR
    fun_prop (disch := positivity)
  have ht := H.continuousWithinAt (s := Ioi 0)
  change Tendsto _ _ _ at ht
  simp only [zero_div,zero_sub,mul_neg,mul_one] at ht
  rw [neg_mul]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds]
    with ε hε h1
  exact (renArea_exact hε (le_of_lt h1)).symm

/-- Classical Nambu–Goto action with its boundary counterterm, not a determinant
of fluctuations. 't Hooft dictionary ℓ²/α′=√λ is an explicit external input. -/
def classicalWeight (ell alphaSq R ε : ℝ) : ℝ := exp (-(ell^2/(2*π*alphaSq))*renArea R ε)

theorem renormalized_classical_weight {ell alphaSq lam R : ℝ} (hR : 0<R)
    (dictionary : ell^2/alphaSq=√lam) :
    Tendsto (classicalWeight ell alphaSq R) (𝓝[>] (0:ℝ)) (𝓝 (exp (√lam))) := by
  have H := ((renArea_limit hR).const_mul (-(ell^2/(2*π*alphaSq)))).rexp
  have h : (-(ell^2/(2*π*alphaSq)))*(-2*π)=√lam := by
    rw [←dictionary];field_simp [pi_ne_zero]
  change Tendsto (fun ε ↦ _) _ _
  simpa only [classicalWeight,h] using H

/-- Exact bridge to the actual planar SYM observable, with the first prefactor
left on the gauge side. The classical disk fixes ONLY the common exponential. -/
theorem circular_Wilson_bridge {R : ℝ} (hR : 0<R) :
    (∀ (lam ell alphaSq : ℝ), ell^2/alphaSq=√lam →
      Tendsto (classicalWeight ell alphaSq R) (𝓝[>] (0:ℝ)) (𝓝 (exp (√lam)))) ∧
    Tendsto (fun lam : ℝ ↦ lam^(3/4:ℝ)*AdS5CFT4.Localization.besselRatio (lam/4)/exp (√lam))
      atTop (𝓝 (√(2/π))) := by
  constructor
  · exact fun _ _ _ h ↦ renormalized_classical_weight hR h
  · convert AdS5CFT4.Localization.planar_strong_coupling using 1
    ext lam
    rw [Real.exp_neg];ring

#print axioms circular_Wilson_bridge
end AdS5CFT4.Localization.WilsonDisk

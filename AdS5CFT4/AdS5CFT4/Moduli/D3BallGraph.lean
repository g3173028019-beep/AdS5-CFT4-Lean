import AdS5CFT4.Moduli.D3BallMinimum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! No rotational symmetry is imposed on a Cartesian cutoff graph.
The polar integral uses ordinary Haar angular measure and factor r².
The angular derivatives of the actual height are not assigned arbitrary
energies: the induced Cartesian metric is I+∇z⊗∇z. -/
noncomputable section
namespace AdS5CFT4.Moduli
open MeasureTheory Matrix Metric Set Filter
open scoped Interval Topology BigOperators

def cartesianBallGram (L z : ℝ) (g : BallSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  (L^2/z^2) • (1+Matrix.replicateCol Unit (fun i ↦ g i) * Matrix.replicateRow Unit (fun i ↦ g i))

/-- Real determinant of the induced metric, including the nondiagonal
terms of generic Cartesian graphs, before angular integration. -/
theorem cartesian_graph_jacobian {L z : ℝ} (hL : 0<L) (hz : 0<z) (g : BallSpace) :
    Real.sqrt (cartesianBallGram L z g).det = L^3/z^3*Real.sqrt (1+‖g‖^2) := by
  have hdot : (fun i ↦ g i) ⬝ᵥ (fun i ↦ g i) = ‖g‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct,sq]
  rw [cartesianBallGram,Matrix.det_smul,Fintype.card_fin,
    Matrix.det_one_add_replicateCol_mul_replicateRow,hdot]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-- A genuine height function with its C¹ Cartesian gradient, in the
neighborhood-wise sense at every point on the closed cutoff ball. -/
structure CartesianBallGraph (b ε : ℝ) where
  z : BallSpace → ℝ
  grad : BallSpace → BallSpace
  zcont : ContinuousOn z (closedBall 0 b)
  gradcont : ContinuousOn grad (closedBall 0 b)
  dz : ∀ x∈closedBall 0 b, HasFDerivAt z (innerSL ℝ (grad x)) x
  pos : ∀ x∈closedBall 0 b, 0<z x
  edge : ∀ ω : BallAngle, z (b • (ω:BallSpace))=ε

theorem on_cutoff_ray {r b : ℝ} (ω : BallAngle) (hr : r∈Icc 0 b) :
    r • (ω:BallSpace) ∈ closedBall 0 b := by
  simpa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1,
    norm_eq_of_mem_sphere] using hr.2

def rayProfile {b ε : ℝ} (P : CartesianBallGraph b ε) (ω : BallAngle) : CutoffProfile b ε where
  z := fun r ↦ P.z (r • (ω:BallSpace))
  dz := fun r ↦ inner ℝ (P.grad (r • (ω:BallSpace))) (ω:BallSpace)
  hcont := P.zcont.comp (by fun_prop) (fun _ ↦ on_cutoff_ray ω)
  hdcont := (P.gradcont.comp (by fun_prop) (fun _ ↦ on_cutoff_ray ω)).inner continuousOn_const
  pos _ hr := P.pos _ (on_cutoff_ray ω hr)
  derivative r hr := by
    have d : HasDerivAt (fun s : ℝ ↦ s • (ω:BallSpace)) (ω:BallSpace) r := by
      simpa using (hasDerivAt_id r).smul_const (ω:BallSpace)
    exact (P.dz _ (on_cutoff_ray ω (Ioo_subset_Icc_self hr))).comp_hasDerivAt r d
  edge := P.edge ω

def fullRay {b ε : ℝ} (P : CartesianBallGraph b ε) (ω : BallAngle) : ℝ :=
  ∫ r in (0:ℝ)..b, graphDensity r (P.z (r • (ω:BallSpace))) ‖P.grad (r • (ω:BallSpace))‖

/-- Pointwise actual polar density is r² times the Cartesian volume
Jacobian; no angular-isometry assumption on z is required. -/
theorem fullRay_jacobian {b ε L : ℝ} (hb : 0≤b) (hL : 0<L) (P : CartesianBallGraph b ε)
    (ω : BallAngle) :
    (∫ r in (0:ℝ)..b, r^2*Real.sqrt (cartesianBallGram L (P.z (r • (ω:BallSpace)))
      (P.grad (r • (ω:BallSpace)))).det) = L^3*fullRay P ω := by
  rw [fullRay,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hb
  intro r hr
  dsimp only
  rw [cartesian_graph_jacobian hL (P.pos _ (on_cutoff_ray ω (Ioo_subset_Icc_self hr)))]
  unfold graphDensity
  ring

theorem ray_comparison {b ε : ℝ} (hb : 0≤b) (P : CartesianBallGraph b ε) (ω : BallAngle) :
    ballPrimitive (b/ε) ≤ fullRay P ω := by
  let Q := rayProfile P ω
  have hc := (profile_rect_cont Q).1
  have cg := (P.gradcont.comp (by fun_prop : ContinuousOn (fun r : ℝ ↦ r • (ω:BallSpace)) (Icc 0 b))
    (fun _ ↦ on_cutoff_ray ω)).norm
  have zc := Q.hcont
  have p := Q.pos
  have hfull : ContinuousOn (fun r ↦ graphDensity r (Q.z r) ‖P.grad (r • (ω:BallSpace))‖) (Icc 0 b) := by
    exact ((continuousOn_id.pow 2).div (zc.pow 3) (fun r hr ↦ pow_ne_zero _ (p r hr).ne')).mul
      (continuousOn_const.add (cg.pow 2)).sqrt
  rw [← uIcc_of_le hb] at hc hfull
  rw [← cal_int hb Q,fullRay]
  apply intervalIntegral.integral_mono_on hb hc.intervalIntegrable hfull.intervalIntegrable
  intro r hr
  refine (calibrated_pointwise (Q.pos r hr) r (Q.dz r)).trans ?_
  unfold graphDensity
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (pow_nonneg (p r hr).le _))
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  have h := abs_real_inner_le_norm (P.grad (r • (ω:BallSpace))) (ω:BallSpace)
  rw [norm_eq_of_mem_sphere,mul_one] at h
  change (inner ℝ (P.grad (r • (ω:BallSpace))) (ω:BallSpace))^2 ≤ ‖P.grad (r • (ω:BallSpace))‖^2
  exact (sq_le_sq).mpr (by simpa using h)

instance : IsFiniteMeasure ballAngularMeasure := by
  unfold ballAngularMeasure
  infer_instance

def cartesianArea {b ε : ℝ} (L : ℝ) (P : CartesianBallGraph b ε) : ℝ :=
  L^3 * ∫ ω : BallAngle, fullRay P ω ∂ballAngularMeasure

theorem nonradial_ball_bound {b ε L : ℝ} (hb : 0≤b) (hL : 0<L) (P : CartesianBallGraph b ε)
    (finiteArea : Integrable (fullRay P) ballAngularMeasure) :
    (4*Real.pi*L^3)*ballPrimitive (b/ε) ≤ cartesianArea L P := by
  have h := integral_mono (μ:=ballAngularMeasure) (integrable_const (ballPrimitive (b/ε)))
    finiteArea (fun ω ↦ ray_comparison hb P ω)
  rw [integral_const,ball_angular_area,smul_eq_mul] at h
  unfold cartesianArea
  calc
    _ = L^3*((4*Real.pi)*ballPrimitive (b/ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

#print axioms fullRay_jacobian
#print axioms nonradial_ball_bound
end AdS5CFT4.Moduli

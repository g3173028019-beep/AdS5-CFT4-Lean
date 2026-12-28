import AdS5CFT4.Moduli.D3Newton
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! A finite-cutoff four-dimensional boundary ball. The spatial Poincaré
metric is L²/z² times the Euclidean metric; the two angular tangents of a
ball profile have Euclidean length r. The calibration is derived for the
three-dimensional hypersurface in H⁴, not copied from an H³ disk. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix MeasureTheory Metric Set Filter
open scoped BigOperators Interval Topology
abbrev BallSpace := EuclideanSpace ℝ (Fin 3)
abbrev BallAngle := Metric.sphere (0:BallSpace) 1
def ballAngularMeasure : Measure BallAngle := (volume : Measure BallSpace).toSphere

theorem ball_angular_area : ballAngularMeasure.real univ = 4*Real.pi := by
  rw [ballAngularMeasure,Measure.toSphere_real_apply_univ,Measure.real,EuclideanSpace.volume_ball_fin_three]
  norm_num [BallSpace, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  ring

/-- Induced metric on a radial graph, using a local unit tangent frame on
the *unit* angular S². dr maps to (radial unit, dz/dr). -/
def ballInducedGram (L r z d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(L^2/z^2)*(1+d^2),(L^2/z^2)*r^2,(L^2/z^2)*r^2]

def graphDensity (r z d : ℝ) := r^2/z^3*Real.sqrt (1+d^2)

theorem actual_ball_density {L z : ℝ} (hL : 0<L) (hz : 0<z) (r d : ℝ) :
    Real.sqrt (ballInducedGram L r z d).det = L^3 * graphDensity r z d := by
  rw [ballInducedGram,Matrix.det_diagonal,Fin.prod_univ_three]
  change Real.sqrt (((L^2/z^2)*(1+d^2))*((L^2/z^2)*r^2)*((L^2/z^2)*r^2)) = _
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by unfold graphDensity; positivity)).mpr
  unfold graphDensity
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

def ballPrimitive (u : ℝ) : ℝ := (u*Real.sqrt (1+u^2)-Real.arsinh u)/2

@[simp] theorem ballPrimitive_zero : ballPrimitive 0 = 0 := by simp [ballPrimitive]

theorem ballPrimitive_derivative (u : ℝ) :
    HasDerivAt ballPrimitive (u^2/Real.sqrt (1+u^2)) u := by
  have hp : 0<1+u^2 := by positivity
  have hs := (((hasDerivAt_id u).pow 2).const_add 1).sqrt hp.ne'
  convert (((hasDerivAt_id u).mul hs).sub (Real.hasDerivAt_arsinh u)).div_const 2 using 1
  · rfl
  · simp [Pi.pow_apply,id_eq]
    have hh : Real.sqrt (1+u^2) ≠ 0 := by positivity
    field_simp
    nlinarith only [Real.sq_sqrt hp.le]

def calibrationDensity (r z d : ℝ) := r^2/z^3*((1-(r/z)*d)/Real.sqrt (1+(r/z)^2))

theorem calibrated_pointwise {z : ℝ} (hz : 0<z) (r d : ℝ) :
    calibrationDensity r z d ≤ graphDensity r z d := by
  unfold calibrationDensity graphDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (r/z+d)]

theorem calibrated_hemisphere (r z : ℝ) :
    calibrationDensity r z (-(r/z)) = graphDensity r z (-(r/z)) := by
  unfold calibrationDensity graphDensity
  congr 1
  rw [neg_sq,div_eq_iff (by positivity),← sq,Real.sq_sqrt (by positivity)]
  ring

theorem primitive_on_graph {z : ℝ→ℝ} {r d : ℝ} (hz : 0<z r) (hd : HasDerivAt z d r) :
    HasDerivAt (fun x ↦ ballPrimitive (x/z x)) (calibrationDensity r (z r) d) r := by
  have hv := (hasDerivAt_id r).div hd hz.ne'
  convert (ballPrimitive_derivative (r/z r)).comp r hv using 1
  · rfl
  · unfold calibrationDensity
    simp only [id_eq]
    field_simp
    <;> ring

structure CutoffProfile (b ε : ℝ) where
  z : ℝ→ℝ
  dz : ℝ→ℝ
  hcont : ContinuousOn z (Icc 0 b)
  hdcont : ContinuousOn dz (Icc 0 b)
  pos : ∀ r∈Icc 0 b, 0<z r
  derivative : ∀ r∈Ioo 0 b, HasDerivAt z (dz r) r
  edge : z b = ε

def ballGraphArea {b ε : ℝ} (L : ℝ) (P : CutoffProfile b ε) : ℝ :=
  ∫ _ : BallAngle, (∫ r in (0:ℝ)..b, Real.sqrt (ballInducedGram L r (P.z r) (P.dz r)).det)
    ∂ballAngularMeasure

theorem ballGraphArea_reduced {b ε L : ℝ} (hb : 0≤b) (hL : 0<L) (P : CutoffProfile b ε) :
    ballGraphArea L P = (4*Real.pi*L^3)*∫ r in (0:ℝ)..b, graphDensity r (P.z r) (P.dz r) := by
  rw [ballGraphArea,integral_const,ball_angular_area,smul_eq_mul,mul_assoc (4*Real.pi)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_Ioo_of_le hb fun r hr ↦ actual_ball_density hL
    (P.pos r (Ioo_subset_Icc_self hr)) r (P.dz r)

theorem profile_rect_cont {b ε : ℝ} (P : CutoffProfile b ε) :
    ContinuousOn (fun r ↦ calibrationDensity r (P.z r) (P.dz r)) (Icc 0 b) ∧
    ContinuousOn (fun r ↦ graphDensity r (P.z r) (P.dz r)) (Icc 0 b) := by
  have c := P.hcont
  have q := P.hdcont
  have p : ∀ r∈Icc 0 b, P.z r ≠ 0 := fun r hr ↦ (P.pos r hr).ne'
  have cU := continuousOn_id.div c p
  have cA := (continuousOn_id.pow 2).div (c.pow 3) (fun r hr ↦ pow_ne_zero _ (p r hr))
  refine ⟨cA.mul ?_,cA.mul (continuousOn_const.add (q.pow 2)).sqrt⟩
  apply (continuousOn_const.sub (cU.mul q)).div (continuousOn_const.add (cU.pow 2)).sqrt
  intro r hr
  change Real.sqrt (1+(r/P.z r)^2) ≠ 0
  positivity

theorem cal_int {b ε : ℝ} (hb : 0≤b) (P : CutoffProfile b ε) :
    (∫ r in (0:ℝ)..b, calibrationDensity r (P.z r) (P.dz r)) = ballPrimitive (b/ε) := by
  have f : ContinuousOn (fun r ↦ calibrationDensity r (P.z r) (P.dz r)) (uIcc 0 b) := by
    rw [uIcc_of_le hb]; exact (profile_rect_cont P).1
  have cU := continuousOn_id.div P.hcont (fun r hr ↦ (P.pos r hr).ne')
  have a : ContinuousOn (fun r ↦ ballPrimitive (r/P.z r)) (Icc 0 b) := by
    exact ((cU.mul (continuousOn_const.add (cU.pow 2)).sqrt).sub
      (Real.continuous_arsinh.comp_continuousOn cU)).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb a
    (fun r hr ↦ primitive_on_graph (P.pos _ (Ioo_subset_Icc_self hr)) (P.derivative r hr))
    f.intervalIntegrable]
  simp [P.edge]

theorem ball_area_calibration {b ε L : ℝ} (hb : 0≤b) (hL : 0<L) (P : CutoffProfile b ε) :
    (4*Real.pi*L^3)*ballPrimitive (b/ε) ≤ ballGraphArea L P := by
  rw [ballGraphArea_reduced hb hL,← cal_int hb P]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨c,q⟩ := profile_rect_cont P
  rw [← uIcc_of_le hb] at c q
  exact intervalIntegral.integral_mono_on hb c.intervalIntegrable q.intervalIntegrable
    (fun r hr ↦ calibrated_pointwise (P.pos _ hr) _ _)

#print axioms actual_ball_density
#print axioms ball_area_calibration
end AdS5CFT4.Moduli

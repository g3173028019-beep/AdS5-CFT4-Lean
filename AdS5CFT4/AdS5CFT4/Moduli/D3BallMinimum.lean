import AdS5CFT4.Moduli.D3BallRT

/-! The calibrating ray field integrates into the hemisphere. Cutoff ε>0
keeps its derivative finite at the edge r=b. No assumption of stationarity
is imposed on the competing radial profiles. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix MeasureTheory Metric Set Filter
open scoped BigOperators Interval Topology

def hemisphereZ (b ε r : ℝ) : ℝ := Real.sqrt (b^2+ε^2-r^2)

theorem hemisphere_pos {ε b r : ℝ} (hε : 0<ε) (hr : r∈Icc 0 b) : 0<hemisphereZ b ε r := by
  apply Real.sqrt_pos.mpr
  nlinarith only [sq_pos_of_pos hε, mul_nonneg (sub_nonneg.mpr hr.2) (add_nonneg (hr.1.trans hr.2) hr.1)]

theorem hemisphere_velocity {ε b r : ℝ} (hε : 0<ε) (hr : r∈Icc 0 b) :
    HasDerivAt (hemisphereZ b ε) (-(r/hemisphereZ b ε r)) r := by
  have hx : b^2+ε^2-r^2 ≠ 0 := (Real.sqrt_pos.mp (hemisphere_pos hε hr)).ne'
  have h := ((hasDerivAt_const r (b^2+ε^2)).sub ((hasDerivAt_id r).pow 2)).sqrt hx
  convert h using 1
  · rfl
  · unfold hemisphereZ
    simp [Pi.pow_apply,id_eq]
    ring

def hemisphereProfile {b ε : ℝ} (hε : 0<ε) : CutoffProfile b ε where
  z := hemisphereZ b ε
  dz := fun r ↦ -(r/hemisphereZ b ε r)
  hcont := by unfold hemisphereZ; fun_prop
  hdcont := by
    apply ContinuousOn.neg
    exact continuousOn_id.div (by fun_prop) (fun r hr ↦ (hemisphere_pos hε hr).ne')
  pos _ := hemisphere_pos hε
  derivative _ hr := hemisphere_velocity hε (Ioo_subset_Icc_self hr)
  edge := by simp [hemisphereZ,Real.sqrt_sq hε.le]

theorem ball_area_hemisphere {b ε L : ℝ} (hb : 0≤b) (hε : 0<ε) (hL : 0<L) :
    ballGraphArea L (hemisphereProfile (b:=b) hε) = (4*Real.pi*L^3)*ballPrimitive (b/ε) := by
  rw [ballGraphArea_reduced hb hL,← cal_int hb (hemisphereProfile (b:=b) hε)]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hb
  intro r hr
  exact (calibrated_hemisphere r _).symm

/-- The value is not a saddle guess: it is attained, and compares to
every admissible radial positive C¹ graph with this cutoff anchoring. -/
theorem RT_ball_attained_radial_minimum {b ε L : ℝ} (hb : 0≤b) (hε : 0<ε) (hL : 0<L) :
    IsLeast (Set.range (ballGraphArea (b:=b) (ε:=ε) L)) ((4*Real.pi*L^3)*ballPrimitive (b/ε)) := by
  refine ⟨⟨hemisphereProfile hε,ball_area_hemisphere hb hε hL⟩,?_⟩
  rintro _ ⟨P,rfl⟩
  exact ball_area_calibration hb hL P

#print axioms RT_ball_attained_radial_minimum
end AdS5CFT4.Moduli

import AdS5CFT4.Moduli.D3HeatedCalibration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrated lower calibration and upper comparison by the actual
vacuum hemisphere for a fixed positive cutoff and bounded heights. -/
noncomputable section
namespace AdS5CFT4.Moduli.HeatBall
open MeasureTheory Set Filter
open scoped Interval Topology

def jet1 (r z d : ℝ) := W r z*(A1 r z+B1 r z*d)

theorem continuous_jet1 {b ε : ℝ} (P : CutoffProfile b ε) :
    ContinuousOn (fun r ↦ jet1 r (P.z r) (P.dz r)) (Icc 0 b) := by
  have cr : ContinuousOn (fun r : ℝ ↦ r) (Icc 0 b) := continuousOn_id
  have cz := P.hcont
  have cd := P.hdcont
  have ss : ContinuousOn (fun r ↦ S r (P.z r)) (Icc 0 b) := ((cr.pow 2).add (cz.pow 2)).sqrt
  have den := (continuousOn_const (c:=(10:ℝ))).mul (ss.pow 3)
  have nz : ∀ r∈Icc 0 b, 10*(S r (P.z r))^3≠0 := fun r hr ↦ mul_ne_zero (by norm_num)
    (pow_ne_zero _ (Spos r (P.pos r hr)).ne')
  have a := (((cr.pow 2).mul (cz.pow 3)).mul (((continuousOn_const (c:=(5:ℝ))).mul
    (ss.pow 2)).sub (cr.pow 2))).div den nz
  have c := (((cr.pow 3).neg).mul (cz.pow 4)).div den nz
  exact (((cr.pow 2).div (cz.pow 3) (fun r hr ↦ pow_ne_zero _ (P.pos r hr).ne')).mul
    (a.add (c.mul cd)))

theorem integral_jet1 {b ε : ℝ} (hb : 0≤b) (P : CutoffProfile b ε) :
    (∫ r in (0:ℝ)..b,jet1 r (P.z r) (P.dz r)) = P1 b ε := by
  have cr : ContinuousOn (fun r : ℝ ↦ r) (Icc 0 b) := continuousOn_id
  have ss : ContinuousOn (fun r ↦ S r (P.z r)) (Icc 0 b) := ((cr.pow 2).add (P.hcont.pow 2)).sqrt
  have cf : ContinuousOn (fun r ↦ P1 r (P.z r)) (Icc 0 b) := (cr.pow 5).div
    (continuousOn_const.mul ss) (fun r hr ↦ mul_ne_zero (by norm_num) (Spos _ (P.pos r hr)).ne')
  have j := continuous_jet1 P
  rw [← uIcc_of_le hb] at j
  unfold jet1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb cf
    (fun r hr ↦ P1_graph_derivative (P.pos _ (Ioo_subset_Icc_self hr)) (P.derivative r hr))
    j.intervalIntegrable]
  simp [P.edge,P1]

theorem heat_cont {b μ : ℝ} {z d : ℝ→ℝ} (cz : ContinuousOn z (Icc 0 b))
    (cd : ContinuousOn d (Icc 0 b)) (hz : ∀r∈Icc 0 b, 0<z r)
    (hblack : ∀r∈Icc 0 b, 0<1-μ*(z r)^4) :
    ContinuousOn (fun r ↦ heatDensity μ r (z r) (d r)) (Icc 0 b) := by
  have c := (continuousOn_id.pow 2).div (cz.pow 3) (fun r hr ↦ pow_ne_zero _ (hz r hr).ne')
  exact c.mul (continuousOn_const.add ((cd.pow 2).div
    (continuousOn_const.sub (continuousOn_const.mul (cz.pow 4))) (fun r hr ↦ (hblack r hr).ne'))).sqrt

theorem heat_integral_lower {b ε μ C : ℝ} (hb : 0≤b) (P : CutoffProfile b ε) (hμ : 0≤μ)
    (hC : 0≤C) (herr : ∀r∈Icc 0 b, errCoeff r (P.z r) ≤ C)
    (hblack : ∀r∈Icc 0 b, 0<1-μ*(P.z r)^4) :
    ballPrimitive (b/ε)+μ*P1 b ε ≤ (1+C*μ^2)*∫ r in (0:ℝ)..b, heatDensity μ r (P.z r) (P.dz r) := by
  have c := (profile_rect_cont P).1
  have j := continuous_jet1 P
  have h := heat_cont P.hcont P.hdcont P.pos hblack
  rw [← uIcc_of_le hb] at c j h
  rw [← cal_int hb P,← integral_jet1 hb P,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add c.intervalIntegrable (j.intervalIntegrable.const_mul μ),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hb (c.add (continuousOn_const.mul j)).intervalIntegrable
    (continuousOn_const.mul h).intervalIntegrable
    (fun r hr ↦ heat_calibration r _ (P.pos r hr) hμ hC (hblack r hr) (herr r hr))

theorem hemisphere_id {b ε r : ℝ} (hε : 0<ε) (hr : r∈Icc 0 b) :
    S r (hemisphereZ b ε r)=S b ε ∧ ε≤hemisphereZ b ε r ∧ hemisphereZ b ε r≤S b ε := by
  have hp := hemisphere_pos hε hr
  have he : (hemisphereZ b ε r)^2 = b^2+ε^2-r^2 := Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  constructor
  · unfold S
    rw [he]; congr 1; ring
  · constructor
    · apply le_of_sq_le_sq _ hp.le
      rw [he]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (add_nonneg (hr.1.trans hr.2) hr.1)]
    · apply le_of_sq_le_sq _ (Spos _ hε).le
      rw [he,Ssq]; linarith only [sq_nonneg r]

theorem sqrt_upper {a : ℝ} (ha : 0<a) (y : ℝ) (hy : 0≤y) :
    Real.sqrt (a^2+y) ≤ a+y/(2*a) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith only [sq_nonneg y]

theorem reciprocal_upper {x X : ℝ} (hx : 0≤x) (hxX : x≤X) (hX : X≤1/2) :
    1/(1-x) ≤ 1+2*X := by
  apply (div_le_iff₀ (by linarith)).mpr
  have h1 : 0≤1+2*X := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hxX h1,mul_nonneg (hx.trans hxX)
    (show 0≤1-2*X by linarith)]

theorem heat_trial_bound {μ z : ℝ} (r : ℝ) (hz : 0<z) (hμ : 0≤μ) (he : 0<1-μ*z^4) :
    heatDensity μ r z (-(r/z)) ≤ graphDensity r z (-(r/z)) + (μ/(1-μ*z^4))*r^4/(2*S r z) := by
  let a := S r z/z
  let e := 1-μ*z^4
  have hs := Spos r hz
  have ha : 0<a := div_pos hs hz
  have ha2 : a^2=1+(r/z)^2 := by unfold a; simp only [div_pow,Ssq]; field_simp; ring
  have hw : 0≤W r z := by unfold W; positivity
  have hbase : 1+(r/z)^2/e = a^2+μ*z^4*(r/z)^2/e := by
    rw [ha2]; field_simp [show e≠0 from he.ne',hz.ne']; unfold e; ring
  have hy : 0≤μ*z^4*(r/z)^2/e := div_nonneg (by positivity) he.le
  have eqr : Real.sqrt (1+(r/z)^2)=a := by rw [← ha2,Real.sqrt_sq ha.le]
  change W r z * Real.sqrt (1+(-(r/z))^2/e) ≤ W r z*Real.sqrt (1+(-(r/z))^2) + _
  rw [neg_sq,eqr,hbase]
  refine (mul_le_mul_of_nonneg_left (sqrt_upper ha _ hy) hw).trans_eq ?_
  unfold e a W
  field_simp [hs.ne',hz.ne',he.ne']
  <;> ring

#print axioms heat_integral_lower
#print axioms heat_trial_bound
end AdS5CFT4.Moduli.HeatBall

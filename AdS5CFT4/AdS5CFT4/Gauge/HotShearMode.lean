import AdS5CFT4.Gauge.HotShearVolterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Genuine normalized small-frequency shear mode, without a frequency-IFT

The compact EF operator is contracting uniformly at |λ|<1/4. It produces a
unique horizon-regular derivative, a UV source bounded away from zero and
a source-normalized horizon amplitude tending to one. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearVolterra
open Real Set Filter MeasureTheory
open scoped Topology NNReal BigOperators Interval

def q (x : Seg) : ℝ := 1+(x:ℝ)+x^2+x^3
def seed (x : Seg) : ℝ := (1+(x:ℝ)+x^2)/q x
theorem q_one (x : Seg) : 1 ≤ q x := by
  have h := x.property.1; unfold q; linarith [sq_nonneg (x:ℝ),pow_nonneg h 3]
private theorem qpos (x : Seg) : 0<q x := zero_lt_one.trans_le (q_one x)
theorem seed_bound (x : Seg) : 0≤seed x ∧ seed x≤1 := by
  have h := x.property.1
  constructor
  · exact div_nonneg (by positivity) (qpos _).le
  · apply (div_le_one (qpos _)).mpr
    unfold q; linarith [pow_nonneg h 3]

def affine (s : ℂ) (X : Space) : Space where
  toFun x := s*((seed x:ℂ) - integralOp X x/(q x:ℂ))
  continuous_toFun := by
    have qc : Continuous q := by unfold q; fun_prop
    have sc : Continuous seed := by unfold seed; fun_prop (disch:=intro x; exact (qpos x).ne')
    exact continuous_const.mul ((Complex.continuous_ofReal.comp sc).sub
      ((operator_cont X).div (Complex.continuous_ofReal.comp qc) (fun x =>
        Complex.ofReal_ne_zero.mpr (qpos x).ne')))

theorem aff_diff (s : ℂ) (X Y : Space) :
    ‖affine s X-affine s Y‖≤2*‖s‖*‖X-Y‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖s*(_-integralOp X x/_) - s*(_-integralOp Y x/_)‖ ≤ _
  rw [show s*((seed x:ℂ)-integralOp X x/(q x:ℂ))-
      s*((seed x:ℂ)-integralOp Y x/(q x:ℂ))=
      -s*(integralOp (X-Y) x/(q x:ℂ)) by rw [op_sub]; ring,
    norm_mul,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (qpos x)]
  calc
    _ ≤ ‖s‖*(2*‖X-Y‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (div_le_self (norm_nonneg _) (q_one _)).trans (op_bound _ _)
    _ = _ := by ring

theorem contracting {s : ℂ} (h : ‖s‖<1/4) : ContractingWith (1/2:ℝ≥0) (affine s) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y; rw [dist_eq_norm,dist_eq_norm]
  exact (aff_diff s X Y).trans (mul_le_mul_of_nonneg_right (by norm_num; linarith) (norm_nonneg _))

def slope (s : ℂ) : Space := if h : ‖s‖<1/4 then (contracting h).fixedPoint else 0
theorem slope_fixed {s : ℂ} (h : ‖s‖<1/4) : affine s (slope s) = slope s := by
  rw [slope,dif_pos h]; exact (contracting h).fixedPoint_isFixedPt
theorem slope_unique {s : ℂ} (h : ‖s‖<1/4) {X : Space} (sol : affine s X=X) : X=slope s := by
  rw [slope,dif_pos h]; exact (contracting h).fixedPoint_unique sol

private theorem aff_zero (s : ℂ) : ‖affine s 0‖≤‖s‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have t : integralOp (0:Space) x = 0 := by
    simp [integralOp,integrand]
  change ‖s*((seed x:ℂ)-integralOp (0:Space) x/(q x:ℂ))‖≤_
  rw [t,zero_div,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (seed_bound _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (seed_bound x).2

theorem slope_bound (s : ℂ) : ‖slope s‖≤2*‖s‖ := by
  by_cases h : ‖s‖<1/4
  · have e := (contracting h).dist_fixedPoint_le (0:Space)
    rw [slope,dif_pos h]
    simpa [dist_eq_norm] using e.trans (show dist (0:Space) (affine s 0)/(1-((1/2:ℝ≥0):ℝ)) ≤
      2*‖s‖ by norm_num [dist_eq_norm]; linarith [aff_zero s])
  · rw [slope,dif_neg h,norm_zero]; positivity

def liftSlope (s : ℂ) (x : ℝ) := slope s (clip x)
def profile (s : ℂ) (x : ℝ) : ℂ := 1-∫ t in x..1, liftSlope s t

theorem slope_cont (s : ℂ) : Continuous (liftSlope s) := (slope s).continuous.comp clipC
theorem profile_horizon (s : ℂ) : profile s 1=1 := by simp [profile]
theorem profile_deriv (s : ℂ) (x : ℝ) :
    HasDerivAt (profile s) (liftSlope s x) x := by
  have h := intervalIntegral.integral_hasDerivAt_left (a:=x) (b:=1) ((slope_cont s).intervalIntegrable x 1)
    ((slope_cont s).stronglyMeasurableAtFilter ..) (slope_cont s).continuousAt
  apply ((hasDerivAt_const x (1:ℂ)).fun_sub h).congr_deriv
  simp

theorem profile_bound (s : ℂ) (x : Seg) : ‖profile s x - 1‖ ≤ 2*‖s‖ := by
  rw [profile,sub_sub_cancel_left,norm_neg]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(x:ℝ)) (b:=1)
    (f:=liftSlope s) (fun t _ => ((slope s).norm_coe_le_norm (clip t)).trans (slope_bound _))
  rw [abs_of_nonneg (sub_nonneg.mpr x.property.2)] at e
  exact e.trans (by nlinarith [mul_nonneg (norm_nonneg s) x.property.1])

theorem UV_tendsto : Tendsto (fun s : ℂ => profile s 0) (𝓝 0) (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun s => profile_bound s (0:unitInterval))
  simpa using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.const_mul 2

theorem UV_nonzero {s : ℂ} (h : ‖s‖<1/4) : profile s 0≠0 := by
  intro z; have b := profile_bound s (0:unitInterval)
  change ‖profile s 0-1‖≤_ at b; rw [z] at b; norm_num at b; linarith

theorem normalized_horizon_zero_frequency :
    Tendsto (fun s : ℂ => profile s 1/profile s 0) (𝓝 0) (𝓝 1) := by
  simp only [profile_horizon,one_div]; simpa using UV_tendsto.inv₀ (one_ne_zero : (1:ℂ)≠0)

#print axioms slope_unique
#print axioms normalized_horizon_zero_frequency
end AdS5CFT4.Gauge.ShearVolterra

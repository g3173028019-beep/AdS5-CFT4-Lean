import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Physical compact EF shear integral operator and its small-frequency bound

Use x=H/r and λ=−iω L²/H. With normalized horizon value f(1)=1 and
w=∂ₓ f, the integrated radial equation reduces to

(1+x+x²+x³)w(x)=λ [1+x+x²−∫₀¹(1+(x/y)³)w(y)dt],
y=x+(1−x)t.

The seemingly singular kernel is bounded by 2 even at the two ends of the
closed exterior. Only the single point x=t=0 is indeterminate, which has zero
angular-parameter measure. The fixed point is therefore continuous through
the horizon *and* the UV edge without postulating continuity in frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearVolterra
open Real Set Filter MeasureTheory
open scoped Topology NNReal BigOperators Interval

abbrev Seg := Set.Icc (0:ℝ) 1
abbrev Space := C(Seg,ℂ)
def clip : ℝ→Seg := projIcc 0 1 zero_le_one
theorem clipC : Continuous clip := continuous_projIcc
def y (x : Seg) (t : ℝ) := (x:ℝ)+(1-x)*(clip t:ℝ)
def sample (x : Seg) (t : ℝ) : Seg := ⟨y x t, by
  obtain ⟨a,b⟩ := x.property
  obtain ⟨c,d⟩ := (clip t).property
  dsimp [y]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr b) c,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]⟩

theorem ybound (x : Seg) (t : ℝ) : (x:ℝ) ≤ y x t :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr x.property.2) (clip t).property.1)

def wgt (x : Seg) (t : ℝ) := 1+((x:ℝ)/y x t)^3

theorem wgt_bound (x : Seg) (t : ℝ) : 0 ≤ wgt x t ∧ wgt x t ≤ 2 := by
  have yy := x.property.1.trans (ybound x t)
  have b : (x:ℝ)/y x t ≤ 1 := by
    by_cases h : y x t=0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne yy (Ne.symm h))).mpr (ybound x t)
  have c : ((x:ℝ)/y x t)^3 ≤ 1 := pow_le_one₀ (div_nonneg x.property.1 yy) b
  have d := pow_nonneg (div_nonneg x.property.1 yy) 3
  constructor <;> dsimp [wgt] <;> linarith

private theorem sample_t (x : Seg) : Continuous (sample x) := by
  apply Continuous.subtype_mk; unfold y
  exact continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp clipC))
private theorem sample_x (t : ℝ) : Continuous (fun x => sample x t) := by
  apply Continuous.subtype_mk; unfold y; fun_prop

def integrand (X : Space) (x : Seg) (t : ℝ) := (wgt x t : ℂ)*X (sample x t)
def integralOp (X : Space) (x : Seg) := ∫ t in (0:ℝ)..1, integrand X x t

private theorem integrand_bound (X : Space) (x : Seg) (t : ℝ) :
    ‖integrand X x t‖ ≤ 2*‖X‖ := by
  rw [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wgt_bound _ _).1]
  exact mul_le_mul (wgt_bound _ _).2 (X.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)

private theorem integrand_m (X : Space) (x : Seg) : Measurable (integrand X x) := by
  have yt : Continuous (y x) := (continuous_subtypeVal.comp (sample_t x))
  apply Measurable.mul
  · exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.add ((measurable_const.div yt.measurable).pow_const 3))
  · exact (X.continuous.comp (sample_t x)).measurable

theorem operator_cont (X : Space) : Continuous (integralOp X) := by
  apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _ => 2*‖X‖)
    (fun x => (integrand_m X x).aestronglyMeasurable)
    (fun x => .of_forall fun t _ => integrand_bound X x t) intervalIntegrable_const
  apply Filter.Eventually.of_forall
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have hp : 0<(clip t:ℝ) := by
    rw [clip,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]; exact ht.1
  have pos (x : Seg) : 0<y x t := by
    by_cases xz : (x:ℝ)=0
    · simpa [y,xz] using hp
    · exact (lt_of_le_of_ne x.property.1 (Ne.symm xz)).trans_le (ybound x t)
  have ys : Continuous (fun x => y x t) := continuous_subtypeVal.comp (sample_x t)
  have wc : Continuous (fun x => wgt x t) := continuous_const.add
    ((continuous_subtypeVal.div ys (fun x => (pos x).ne')).pow 3)
  exact (Complex.continuous_ofReal.comp wc).mul (X.continuous.comp (sample_x t))

theorem op_bound (X : Space) (x : Seg) : ‖integralOp X x‖≤2*‖X‖ := by
  have p := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (fun t _ => integrand_bound X x t)
  simpa [integralOp] using p

private theorem integrable_int (X : Space) (x : Seg) :
    IntervalIntegrable (integrand X x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.mono' (g:=fun _ => 2*‖X‖) (integrableOn_const (by simp))
    (integrand_m X x).aestronglyMeasurable
  exact .of_forall fun t => integrand_bound X x t

theorem op_sub (X Y : Space) (x : Seg) :
    integralOp (X-Y) x=integralOp X x-integralOp Y x := by
  unfold integralOp
  rw [←intervalIntegral.integral_sub (integrable_int X x) (integrable_int Y x)]
  congr 1; ext t; simp [integrand,mul_sub]
#print axioms op_bound
end AdS5CFT4.Gauge.ShearVolterra

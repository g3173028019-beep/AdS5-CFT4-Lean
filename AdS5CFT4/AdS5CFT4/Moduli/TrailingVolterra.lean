import AdS5CFT4.Gauge.HotShearMode
/-! Dimension-independent Volterra angular kernel on the same compact worldsheet
interval used for hot Einstein shear. In the NG string the determinant supplies
the second, not the third, power of x/y. The convergence proof covers the
potentially singular UV end; d=3 specializes exactly to the Einstein operator. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Volterra
open AdS5CFT4.Gauge.ShearVolterra Real Set Filter MeasureTheory
open scoped Topology NNReal BigOperators Interval
def wwgt (d : ℕ) (x : Seg) (t : ℝ) := 1+((x:ℝ)/y x t)^d

theorem wwgt_bound (d : ℕ) (x : Seg) (t : ℝ) : 0 ≤ wwgt d x t ∧ wwgt d x t ≤ 2 := by
  have yy := x.property.1.trans (ybound x t)
  have b : (x:ℝ)/y x t ≤ 1 := by
    by_cases h : y x t=0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne yy (Ne.symm h))).mpr (ybound x t)
  have c : ((x:ℝ)/y x t)^d ≤ 1 := pow_le_one₀ (div_nonneg x.property.1 yy) b
  have d := pow_nonneg (div_nonneg x.property.1 yy) d
  constructor <;> dsimp [wwgt] <;> linarith

private theorem sample_t (x : Seg) : Continuous (sample x) := by
  apply Continuous.subtype_mk; unfold y
  exact continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp clipC))
private theorem sample_x (t : ℝ) : Continuous (fun x => sample x t) := by
  apply Continuous.subtype_mk; unfold y; fun_prop

def wintegrand (d : ℕ) (X : Space) (x : Seg) (t : ℝ) := (wwgt d x t : ℂ)*X (sample x t)
def wintegralOp (d : ℕ) (X : Space) (x : Seg) := ∫ t in (0:ℝ)..1, wintegrand d X x t

private theorem wintegrand_bound (d : ℕ) (X : Space) (x : Seg) (t : ℝ) :
    ‖wintegrand d X x t‖ ≤ 2*‖X‖ := by
  rw [wintegrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wwgt_bound d _ _).1]
  exact mul_le_mul (wwgt_bound d _ _).2 (X.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)

private theorem wintegrand_m (d : ℕ) (X : Space) (x : Seg) : Measurable (wintegrand d X x) := by
  have yt : Continuous (y x) := (continuous_subtypeVal.comp (sample_t x))
  apply Measurable.mul
  · exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.add ((measurable_const.div yt.measurable).pow_const d))
  · exact (X.continuous.comp (sample_t x)).measurable

theorem woperator_cont (d : ℕ) (X : Space) : Continuous (wintegralOp d X) := by
  apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _ => 2*‖X‖)
    (fun x => (wintegrand_m d X x).aestronglyMeasurable)
    (fun x => .of_forall fun t _ => wintegrand_bound d X x t) intervalIntegrable_const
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
  have wc : Continuous (fun x => wwgt d x t) := continuous_const.add
    ((continuous_subtypeVal.div ys (fun x => (pos x).ne')).pow d)
  exact (Complex.continuous_ofReal.comp wc).mul (X.continuous.comp (sample_x t))

theorem wop_bound (d : ℕ) (X : Space) (x : Seg) : ‖wintegralOp d X x‖≤2*‖X‖ := by
  have p := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (fun t _ => wintegrand_bound d X x t)
  simpa [wintegralOp] using p

private theorem wintegrable_int (d : ℕ) (X : Space) (x : Seg) :
    IntervalIntegrable (wintegrand d X x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.mono' (g:=fun _ => 2*‖X‖) (integrableOn_const (by simp))
    (wintegrand_m d X x).aestronglyMeasurable
  exact .of_forall fun t => wintegrand_bound d X x t

theorem wop_sub (d : ℕ) (X Y : Space) (x : Seg) :
    wintegralOp d (X-Y) x=wintegralOp d X x-wintegralOp d Y x := by
  unfold wintegralOp
  rw [←intervalIntegral.integral_sub (wintegrable_int d X x) (wintegrable_int d Y x)]
  congr 1; ext t; simp [wintegrand,mul_sub]

theorem einstein_specialization (X : Space) (x : Seg) :
    wintegralOp 3 X x = integralOp X x :=rfl
#print axioms woperator_cont
#print axioms wop_sub
end AdS5CFT4.Moduli.Trailing.Volterra

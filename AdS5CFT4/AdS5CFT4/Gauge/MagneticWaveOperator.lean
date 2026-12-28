import AdS5CFT4.Gauge.HotShearVolterra
/-! # Ingoing compact kernel for arbitrary magnetic shear masses
The singular angular ratio is exactly that of the verified unsourced
neutral wave operator. Multiplication by the actual compact mass and its
inverse, plus a nonsingular averaging operator, suffices; no pointwise
limit is asserted at the corner x=t=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open ShearVolterra MeasureTheory Real Set Filter
open scoped Topology Interval
def avgF (X:Space) (x:Seg):=∫ t in (0:ℝ)..1,X (sample x t)
theorem sampleTC (x:Seg):Continuous (sample x):=by
  apply Continuous.subtype_mk;unfold y;exact continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp clipC))
theorem sampleXC (t:ℝ):Continuous (fun x=>sample x t):=by apply Continuous.subtype_mk;unfold y;fun_prop
def avg (X:Space):Space where
  toFun:=avgF X
  continuous_toFun:=by
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>‖X‖)
      (fun x=>(X.continuous.comp (sampleTC x)).aestronglyMeasurable)
      (fun x=>.of_forall fun t _=>X.norm_coe_le_norm _) intervalIntegrable_const
    exact .of_forall fun t _=>X.continuous.comp (sampleXC t)
def neutral (X:Space):Space:=⟨integralOp X,operator_cont X⟩
theorem avg_bound (X:Space):‖avg X‖≤‖X‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr;intro x
  change ‖∫t in (0:ℝ)..1,X (sample x t)‖≤‖X‖
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t=>X (sample x t)) (fun t _=>X.norm_coe_le_norm _)
theorem avg_sub (X Y:Space):avg (X-Y)=avg X-avg Y:=by
  ext x;exact intervalIntegral.integral_sub ((X.continuous.comp (sampleTC x)).intervalIntegrable ..) ((Y.continuous.comp (sampleTC x)).intervalIntegrable ..)
theorem avg_zero:avg 0=0:=by ext x;change (∫_ in (0:ℝ)..1,(0:ℂ))=0;simp
theorem neutral_bound (X:Space):‖neutral X‖≤2*‖X‖:= (ContinuousMap.norm_le _ (by positivity)).mpr (op_bound X)
theorem neutral_sub (X Y:Space):neutral (X-Y)=neutral X-neutral Y:=by ext x;exact op_sub X Y x
theorem neutral_zero:neutral 0=0:=by ext x;simp [neutral,integralOp,integrand]
/-- M and I are multiplication by the compact mass and its reciprocal. -/
def kernel (M I X:Space):Space:=avg X+I*(neutral (M*X)-avg (M*X))
theorem kernel_sub (M I X Y:Space):kernel M I (X-Y)=kernel M I X-kernel M I Y:=by
  unfold kernel;rw [mul_sub M X Y,neutral_sub,avg_sub,avg_sub];ring
theorem kernel_zero (M I:Space):kernel M I 0=0:=by simp [kernel,avg_zero,neutral_zero]
theorem kernel_bound (M I X:Space):‖kernel M I X‖≤(1+3*‖I‖*‖M‖)*‖X‖:=by
  unfold kernel
  calc
    _≤‖avg X‖+‖I‖*‖neutral (M*X)-avg (M*X)‖:=(norm_add_le (avg X) (I*(neutral (M*X)-avg (M*X)))).trans (add_le_add_right (norm_mul_le I (neutral (M*X)-avg (M*X))) _)
    _≤‖X‖+‖I‖*(2*‖M*X‖+‖M*X‖):=by
      gcongr
      · exact avg_bound X
      · exact (norm_sub_le (neutral (M*X)) (avg (M*X))).trans (add_le_add (neutral_bound _) (avg_bound _))
    _≤‖X‖+‖I‖*(2*(‖M‖*‖X‖)+‖M‖*‖X‖):=by gcongr <;>exact norm_mul_le M X
    _=_:=by ring
#print axioms kernel_bound
end AdS5CFT4.Gauge.MagneticShear.Compact

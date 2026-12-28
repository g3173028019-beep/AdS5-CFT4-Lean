import AdS5CFT4.Gauge.HotShearVolterra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compact radial operators for the helicity-one black-brane channel

Unlike the helicity-two h₁₂ absorption mode, this channel carries a
gauge-invariant longitudinal electric source and a conserved momentum
charge. Integrating the radial Einstein constraint with the UV source set
to zero before solving leaves only regular averages on the full segment.
These bounded operators are actual Lebesgue integrals, not sampled data. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorShear
open Real Set Filter MeasureTheory
open ShearVolterra (Seg clip clipC sample y)
open scoped Topology BigOperators Interval
abbrev S := C(Seg,ℝ)

def zero : Seg := ⟨0,by norm_num⟩
def one : Seg := ⟨1,by norm_num⟩
def right (x t : Seg) : Seg := ⟨(x:ℝ)+(1-x)*t,by
  have a := x.property; have b := t.property
  constructor <;> nlinarith [a.1, a.2, b.1, b.2, mul_nonneg (sub_nonneg.mpr a.2) b.1,
    mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2)]⟩
def left (x t : Seg) : Seg := ⟨(x:ℝ)*t,mul_nonneg x.property.1 t.property.1,
  mul_le_one₀ x.property.2 t.property.1 t.property.2⟩

private theorem rightC : Continuous (fun p : Seg×Seg => right p.1 p.2) := by
  apply Continuous.subtype_mk; fun_prop
private theorem leftC : Continuous (fun p : Seg×Seg => left p.1 p.2) := by
  apply Continuous.subtype_mk; fun_prop

/-- A joint continuous kernel can be averaged in its second unit coordinate. -/
def avg (K : C(Seg×Seg,ℝ)) : S where
  toFun x := ∫ t in (0:ℝ)..1, K (x,clip t)
  continuous_toFun := by
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _ => ‖K‖)
      (fun x => (K.continuous.comp (continuous_const.prodMk clipC)).aestronglyMeasurable)
      (fun x => .of_forall fun t _ => K.norm_coe_le_norm _) intervalIntegrable_const
    exact .of_forall fun t _ => K.continuous.comp (continuous_id.prodMk continuous_const)

private theorem avg_le (K : C(Seg×Seg,ℝ)) : ‖avg K‖≤‖K‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr; intro x
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (f:=fun t => K (x,clip t)) (fun t _ => K.norm_coe_le_norm _)
  simpa [avg] using h

def Rkernel (n : ℕ) (X : S) : C(Seg×Seg,ℝ) where
  toFun p := (right p.1 p.2 : ℝ)^n * X (right p.1 p.2)
  continuous_toFun := ((continuous_subtypeVal.comp rightC).pow n).mul (X.continuous.comp rightC)
def Lkernel (X : S) : C(Seg×Seg,ℝ) where
  toFun p := (p.2:ℝ)^3*X (left p.1 p.2)
  continuous_toFun := by
    exact ((continuous_subtypeVal.comp continuous_snd).pow 3).mul (X.continuous.comp leftC)
def R (n : ℕ) (X : S) := avg (Rkernel n X)
def A (X : S) := avg (Lkernel X)
def M (n : ℕ) (X : S) := R n X zero

private theorem factor {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) : |x^n|≤1 := by
  rw [abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2
theorem Rbound (n : ℕ) (X : S) : ‖R n X‖ ≤ ‖X‖ := by
  apply (avg_le _).trans; apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro p
  change |((right p.1 p.2:ℝ)^n)*X (right p.1 p.2)|≤_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (factor (right p.1 p.2).property n) |>.trans (X.norm_coe_le_norm _)
theorem Abound (X : S) : ‖A X‖ ≤ ‖X‖ := by
  apply (avg_le _).trans; apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro p; change |((p.2:ℝ)^3)*X (left p.1 p.2)|≤_; rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (factor p.2.property 3) |>.trans (X.norm_coe_le_norm _)
theorem Mbound (n : ℕ) (X : S) : |M n X|≤‖X‖ := ((R n X).norm_coe_le_norm _).trans (Rbound _ _)

private theorem avg_sub (X Y : C(Seg×Seg,ℝ)) : avg (X-Y)=avg X-avg Y := by
  ext x
  exact intervalIntegral.integral_sub (f:=fun t => X (x,clip t)) (g:=fun t => Y (x,clip t))
    ((X.continuous.comp (continuous_const.prodMk clipC)).intervalIntegrable 0 1)
    ((Y.continuous.comp (continuous_const.prodMk clipC)).intervalIntegrable 0 1)

theorem R_sub (n : ℕ) (X Y : S) : R n (X-Y)=R n X-R n Y := by
  rw [R,show Rkernel n (X-Y)=Rkernel n X-Rkernel n Y by ext p; simp [Rkernel,mul_sub],avg_sub]; rfl
theorem A_sub (X Y : S) : A (X-Y)=A X-A Y := by
  rw [A,show Lkernel (X-Y)=Lkernel X-Lkernel Y by ext p; simp [Lkernel,mul_sub],avg_sub]; rfl
theorem M_sub (n : ℕ) (X Y : S) : M n (X-Y)=M n X-M n Y := by
  simp [M,R_sub]

theorem M_one : M 3 (1:S)=1/4 := by
  change (∫ t in (0:ℝ)..1, (right zero (clip t):ℝ)^3*1)=_
  rw [intervalIntegral.integral_congr (g:=fun t : ℝ => t^3) (by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht
    simp [right,zero,clip,projIcc_of_mem zero_le_one ht]),integral_pow]
  norm_num

def Q (X : S) : S where
  toFun x := 1-(1-(x:ℝ))*R 0 X x
  continuous_toFun := continuous_const.sub
    ((continuous_const.sub continuous_subtypeVal).mul (R 0 X).continuous)

theorem Q_one_diff (X : S) : ‖Q X - 1‖≤‖X‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr; intro x
  change |1-(1-(x:ℝ))*R 0 X x-1|≤_
  rw [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr x.property.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [x.property.1])).trans
    (((R 0 X).norm_coe_le_norm _).trans (Rbound _ _))

theorem Q_lip (X Y : S) : ‖Q X-Q Y‖ ≤ ‖X-Y‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr; intro x
  have h := congrArg (fun W : S => W x) (R_sub 0 X Y)
  change R 0 (X-Y) x=R 0 X x-R 0 Y x at h
  change |(1-(1-(x:ℝ))*R 0 X x)-(1-(1-(x:ℝ))*R 0 Y x)|≤_
  rw [show (1-(1-(x:ℝ))*R 0 X x)-(1-(1-(x:ℝ))*R 0 Y x)=-(1-(x:ℝ))*R 0 (X-Y) x by rw [h]; ring,abs_mul,abs_neg,
    abs_of_nonneg (sub_nonneg.mpr x.property.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [x.property.1])).trans
    (((R 0 (X-Y)).norm_coe_le_norm _).trans (Rbound _ _))

#print axioms M_one
#print axioms Q_lip
end AdS5CFT4.Gauge.VectorShear

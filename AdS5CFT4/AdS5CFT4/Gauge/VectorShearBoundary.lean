import AdS5CFT4.Gauge.VectorShearEigen

/-! # The original sourceless UV / regular EF horizon eigenproblem

The scaled electric source and radial charge obey the original (not merely
its low-frequency truncation) vector master equation. Its UV source is
exactly zero, with nonzero boundary response, at the constructed frequency.
All endpoints and changes of variables are taken before any small-k limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorShear
open Real Set Filter MeasureTheory
open ShearVolterra (Seg clip clipC q q_one)
open scoped Topology BigOperators Interval

def extn (W : S) (x : ℝ) := W (clip x)
private theorem extnC (W : S) : Continuous (extn W) := W.continuous.comp clipC
theorem extn_at (W : S) (x : Seg) : extn W (x:ℝ)=W x := by
  unfold extn; exact congrArg W (projIcc_of_mem zero_le_one x.property)
private theorem right_frame (n : ℕ) (W : S) (x : Seg) :
    (1-(x:ℝ))*R n W x=∫ t in (x:ℝ)..1, t^n*extn W t := by
  let g := fun t : ℝ => t^n*extn W t
  have eq (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      Rkernel n W (x,clip t) = g ((x:ℝ)+(1-x)*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have yval : (right x (clip t):ℝ) = (x:ℝ)+(1-x)*t := by
      simp [right,clip,projIcc_of_mem zero_le_one ht]
    simp only [Rkernel, ContinuousMap.coe_mk, g]
    rw [←yval,extn_at]
  have cd := intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) g (1-(x:ℝ)) (x:ℝ)
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at cd
  change (1-(x:ℝ))*(∫ t in 0..1, Rkernel n W (x,clip t))=_
  rw [intervalIntegral.integral_congr eq]; exact cd

theorem left_frame (W : S) (x : Seg) :
    (x:ℝ)^4*A W x=∫ t in (0:ℝ)..(x:ℝ), t^3*extn W t := by
  let g := fun t : ℝ => t^3*extn W t
  have eq (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      (x:ℝ)^3*Lkernel W (x,clip t) = g ((x:ℝ)*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have yval : (left x (clip t):ℝ)=(x:ℝ)*t := by simp [left,clip,projIcc_of_mem zero_le_one ht]
    change (x:ℝ)^3*((clip t:ℝ)^3*W (left x (clip t))) = ((x:ℝ)*t)^3*extn W ((x:ℝ)*t)
    rw [←yval,extn_at,yval]; simp [clip,projIcc_of_mem zero_le_one ht,mul_pow]; ring
  have cd := intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) g (x:ℝ) 0
  simp only [mul_zero,add_zero,mul_one,zero_add,smul_eq_mul] at cd
  change (x:ℝ)^4*(∫ t in 0..1, Lkernel W (x,clip t))=_
  rw [show (x:ℝ)^4=(x:ℝ)*x^3 by ring,mul_assoc,←intervalIntegral.integral_const_mul,intervalIntegral.integral_congr eq]; exact cd

theorem mass_integral (n : ℕ) (W : S) : M n W=∫ t in (0:ℝ)..1, t^n*extn W t := by
  simpa [M,zero] using right_frame n W zero

theorem Q_integral (W : S) (x : Seg) : Q W x=1-∫ t in (x:ℝ)..1,extn W t := by
  change 1-(1-(x:ℝ))*R 0 W x=_
  rw [right_frame]; simp
private theorem split_mass (W : S) (x : Seg) :
    M 3 W=(x:ℝ)^4*A W x+(1-(x:ℝ))*R 3 W x := by
  rw [mass_integral,left_frame,right_frame]
  have c : Continuous (fun t : ℝ => t^3*extn W t) := (continuous_id.pow 3).mul (extnC W)
  exact (intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (x:ℝ))
    (c.intervalIntegrable (x:ℝ) 1)).symm
private theorem R0_scalar (a : ℝ) (W : S) (x : Seg) : R 0 (a•W) x=a*R 0 W x := by
  change (∫ t in (0:ℝ)..1, (right x (clip t):ℝ)^0*(a*W (right x (clip t))))=_
  simp only [pow_zero,one_mul,intervalIntegral.integral_const_mul]; congr 1
  change _=(∫ t in (0:ℝ)..1, (right x (clip t):ℝ)^0*W (right x (clip t))); simp
private theorem M_balance (p : ℝ) {W : S} (h : good W) : M 3 (V p W)=-eig p W := by
  rw [mass_integral]
  have id (t : ℝ) : t^3*extn (V p W) t=eig p W*(t^3*extn W t)+p*(t^3*extn (Q W) t) := by
    change t^3*(eig p W*W _+p*Q W _)=_; unfold extn; ring
  have c (Y : S) : Continuous (fun t : ℝ=>t^3*extn Y t) := (continuous_id.pow 3).mul (extnC Y)
  simp_rw [id]; rw [intervalIntegral.integral_add (((c W).const_mul _).intervalIntegrable _ _)
    (((c (Q W)).const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,←mass_integral,←mass_integral]
  have hd := denom_lo h
  have nz : denom W ≠ 0 := by linarith
  unfold eig num; field_simp [nz]; unfold denom; ring

theorem constitutive {p : ℝ} (small : |p|<1/64) (x : Seg) :
    (1-(x:ℝ)^4)*branch p small x=rate p small*Q (branch p small) x + (x:ℝ)*A (V p (branch p small)) x := by
  let W := branch p small
  have fx := congrArg (fun Y : S => Y x) (branch_fixed p small)
  change (-R 0 (U p W) x+coeff x*A (V p W) x-R 3 (V p W) x)/q x=W x at fx
  rw [div_eq_iff (zero_lt_one.trans_le (q_one x)).ne', U, R0_scalar] at fx
  have sm := split_mass (V p W) x
  rw [M_balance p (branch_good p small)] at sm
  change (1-(x:ℝ)^4)*W x=eig p W*Q W x+_*(A (V p W) x)
  change (1-(x:ℝ)^4)*W x=eig p W*(1-(1-(x:ℝ))*R 0 W x)+_*(A (V p W) x)
  unfold q coeff at fx
  linear_combination - (1-(x:ℝ))*fx + sm

theorem cut_mass (W : S) (x : Seg) : M 3 W=(x:ℝ)^4*A W x+(1-(x:ℝ))*R 3 W x := split_mass W x
theorem scalar_R0 (a : ℝ) (W : S) (x : Seg) : R 0 (a•W) x=a*R 0 W x := R0_scalar a W x

#print axioms constitutive
end AdS5CFT4.Gauge.VectorShear

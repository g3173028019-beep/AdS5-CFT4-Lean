import AdS5CFT4.Localization.CircleImageKernel
/-! # Actual harmonic image derivatives and uniform local jet bounds
Before differentiating a periodic sum, obtain the genuine first
and second coordinate derivatives of the central kernel. The
radial/one-periodic-coordinate Laplacian in 2p+2 transverse
dimensions annihilates this profile. Bounds in any patch with
squared distance ≥a²>0 control both derivatives by a constant
times the original positive kernel, to allow justified termwise
differentiation of the image series.
-/
noncomputable section
open Real
namespace AdS5CFT4.Localization.CircleImageJets
open CircleImageKernel

def denom(c x:ℝ):ℝ:=c^2+x^2
def jet1(p c x:ℝ):ℝ:=(-2*p)*x*kernel (p+1) c x
def jet2(p c x:ℝ):ℝ:=(-2*p)*kernel (p+1) c x+
  4*p*(p+1)*x^2*kernel (p+2) c x

theorem kernel_sym(p c x:ℝ):kernel p c x=kernel p x c:=by unfold kernel;rw [add_comm]
theorem kernel_positive(p:ℝ){c x:ℝ}(H:0<denom c x):0<kernel p c x:=Real.rpow_pos_of_pos H _
theorem kernel_step(p:ℝ){c x:ℝ}(H:0<denom c x):
    kernel (p+1) c x=kernel p c x/denom c x:=by
  unfold kernel denom at *
  rw [show -(p+1)= -p-1 by ring,Real.rpow_sub H,Real.rpow_one]
theorem kernel_step2(p:ℝ){c x:ℝ}(H:0<denom c x):
    kernel (p+2) c x=kernel p c x/(denom c x)^2:=by
  unfold kernel denom at *
  rw [show -(p+2)= -p-2 by ring,Real.rpow_sub H,Real.rpow_two]

theorem kernel_first(p:ℝ){c x:ℝ}(H:0<denom c x):
    HasDerivAt (kernel p c) (jet1 p c x) x:=by
  have F:=((hasDerivAt_id' x).pow 2).const_add (c^2)
  have G:=F.rpow_const (p:= -p) (Or.inl H.ne')
  unfold kernel jet1
  convert G using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  unfold kernel
  rw [show -(p+1)= -p-1 by ring]
  ring
theorem kernel_second(p:ℝ){c x:ℝ}(H:0<denom c x):
    HasDerivAt (jet1 p c) (jet2 p c x) x:=by
  have G:=((hasDerivAt_id' x).mul (kernel_first (p+1) H)).const_mul (-2*p)
  unfold jet1 jet2
  convert G using 1
  · funext y;change -2*p*y*kernel (p+1) c y= -2*p*(y*kernel (p+1) c y);ring
  · unfold jet1
    rw [show p+1+1=p+2 by ring]
    ring

theorem central_harmonic(p:ℝ){r z:ℝ}(R:0<r):
    jet2 p z r+jet2 p r z+2*p/r*jet1 p z r=0:=by
  have H:0<denom r z:=by unfold denom;positivity
  unfold jet2 jet1
  rw [kernel_sym (p+1) z r,kernel_sym (p+2) z r]
  rw [kernel_step p H,kernel_step2 p H]
  unfold denom
  field_simp [R.ne',H.ne']
  <;>ring

theorem quotient_bounds{a c x:ℝ}(A:0<a)(H:a^2 ≤ denom c x):
    1/denom c x ≤ 1/a^2 ∧ |x|/denom c x ≤ 1/a ∧ x^2/(denom c x)^2 ≤ 1/a^2:=by
  have D:0<denom c x:=lt_of_lt_of_le (by positivity) H
  have X:x^2 ≤ denom c x:=by unfold denom;linarith [sq_nonneg c]
  have M:a*|x| ≤ denom c x:=by nlinarith only [sq_nonneg (a-|x|),sq_abs x,H,X]
  constructor
  · exact one_div_le_one_div_of_le (by positivity) H
  constructor
  · rw [div_le_div_iff₀ D A];simpa [mul_comm] using M
  · rw [div_le_div_iff₀ (by positivity :0<(denom c x)^2) (by positivity:0<a^2)]
    nlinarith only [mul_le_mul_of_nonneg_left X (sq_nonneg a),
      mul_le_mul_of_nonneg_left H D.le]
theorem first_bound{p a c x:ℝ}(P:0 ≤ p)(A:0<a)(H:a^2 ≤ denom c x):
    |jet1 p c x| ≤ (2*p/a)*kernel p c x:=by
  have D:0<denom c x:=lt_of_lt_of_le (by positivity) H
  have K:0<kernel p c x:=kernel_positive p D
  have E:0<kernel (p+1) c x:=kernel_positive (p+1) D
  unfold jet1
  rw [abs_mul,abs_mul,abs_of_pos E,abs_of_nonpos (by linarith: -2*p ≤ 0),kernel_step p D]
  have Q:|x|/denom c x ≤ 1/a:=(quotient_bounds A H).2.1
  calc _ = (2*p*(|x|/denom c x))*kernel p c x := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ K.le
         simpa [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left Q (show 0 ≤ 2*p by positivity)
theorem second_bound{p a c x:ℝ}(P:0 ≤ p)(A:0<a)(H:a^2 ≤ denom c x):
    |jet2 p c x| ≤ ((2*p+4*p*(p+1))/a^2)*kernel p c x:=by
  have D:0<denom c x:=lt_of_lt_of_le (by positivity) H
  have K:0<kernel p c x:=kernel_positive p D
  have E:0<kernel (p+1) c x:=kernel_positive (p+1) D
  have F:0<kernel (p+2) c x:=kernel_positive (p+2) D
  unfold jet2
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonpos (show -2*p ≤ 0 by linarith),abs_of_pos E,
    abs_of_nonneg (show 0 ≤ 4*p*(p+1)*x^2*kernel (p+2) c x by positivity),
    kernel_step p D,kernel_step2 p D]
  have Q:=quotient_bounds A H
  have G:=mul_le_mul_of_nonneg_left Q.1 (show 0 ≤ 2*p by positivity)
  have J:=mul_le_mul_of_nonneg_left Q.2.2 (show 0 ≤ 4*p*(p+1) by positivity)
  calc _ = (2*p*(1/denom c x)+4*p*(p+1)*(x^2/(denom c x)^2))*kernel p c x := by ring
       _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ K.le
          calc _ ≤ 2*p*(1/a^2)+4*p*(p+1)*(1/a^2) := add_le_add G J
               _ = _ := by ring

#print axioms kernel_first
#print axioms kernel_second
#print axioms central_harmonic
#print axioms first_bound
#print axioms second_bound
end AdS5CFT4.Localization.CircleImageJets

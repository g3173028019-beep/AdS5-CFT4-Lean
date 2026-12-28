import AdS5CFT4.Perturbative.BESCuspDressingKernel
/-! # First nontrivial dressing convolution, with uniform thermal remainder.
The odd kernel contributes g² t r/4 and the even kernel starts at
1/2, so the doubled physical dressing kernel has leading g⁴ t M₂.
All next-order errors are estimated before the r-integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
theorem odd_even_product (g t r s:ℝ):
    |K1 g t r*K0 g r s-g^2*t*r/8|≤
      g^4*|t*r| *((t^2+r^2)/6+(r^2+s^2)/8):=by
  have E:K1 g t r*K0 g r s-g^2*t*r/8=
      (K1 g t r-g^2*t*r/4)*K0 g r s+(g^2*t*r/4)*(K0 g r s-1/2):=by ring
  rw [E]
  calc _≤|(K1 g t r-g^2*t*r/4)*K0 g r s|+|(g^2*t*r/4)*(K0 g r s-1/2)|:=abs_add_le _ _
       _≤(g^4*|t*r| *(t^2+r^2)/3)*(1/2)+(g^2*|t*r| /4)*(g^2*(r^2+s^2)/2):=by
         rw [abs_mul,abs_mul]
         apply add_le_add
         · exact mul_le_mul (K1_second _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by positivity)
         · have A:|g^2*t*r/4|=g^2*|t*r| /4:=by rw [show g^2*t*r=(g^2)*(t*r) by ring,abs_div,abs_mul,abs_of_nonneg (sq_nonneg g),abs_of_pos (by norm_num:(0:ℝ)<4)]
           rw [A];exact mul_le_mul_of_nonneg_left (K0_deficit _ _ _) (by positivity)
       _=_:=by ring
def dResidual (g t s r:ℝ):ℝ:=z r*(K1 g t r*K0 g r s-g^2*t*r/8)
def dMajor (g t s r:ℝ):ℝ:=(g^4*|t|)*(((t^2/6+s^2/8)*boseMoment 2 r)+(7/24)*boseMoment 4 r)
theorem d_major_L1 (g t s:ℝ):IntegrableOn (dMajor g t s) (Ioi (0:ℝ)):=by
  unfold dMajor
  exact (((bose_L1 2 (by decide)).const_mul _).add ((bose_L1 4 (by decide)).const_mul _)).const_mul _
theorem d_residual_bound (g t s:ℝ) {r:ℝ} (R:0<r):‖dResidual g t s r‖≤dMajor g t s r:=by
  unfold dResidual
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos R)]
  calc _≤z r*(g^4*|t*r| *((t^2+r^2)/6+(r^2+s^2)/8)):=mul_le_mul_of_nonneg_left (odd_even_product _ _ _ _) (z_pos R)
       _=_:=by unfold dMajor;rw [abs_mul,abs_of_nonneg R.le,←show z r*r=boseMoment 2 r by simpa using thermal_power 1 r,←show z r*r^3=boseMoment 4 r by simpa using thermal_power 3 r];ring
theorem actual_d_residual (g t s:ℝ):
    Kd g t s-g^4*t*moment 2=8*g^2*(∫r in Ioi (0:ℝ),dResidual g t s r):=by
  have L:IntegrableOn (fun r=>z r*(g^2*t*r/8)) (Ioi (0:ℝ)):=by
    have E:(fun r:ℝ=>z r*(g^2*t*r/8))=fun r=>(g^2*t/8)*boseMoment 2 r:=by
      funext r;rw [←show z r*r=boseMoment 2 r by simpa using thermal_power 1 r];ring
    rw [E];exact (bose_L1 2 (by decide)).const_mul _
  have E:(∫r in Ioi (0:ℝ),z r*(g^2*t*r/8))=(g^2*t/8)*moment 2:=by
    have K:(fun r:ℝ=>z r*(g^2*t*r/8))=fun r=>(g^2*t/8)*boseMoment 2 r:=by
      funext r;rw [←show z r*r=boseMoment 2 r by simpa using thermal_power 1 r];ring
    rw [K,integral_const_mul,bose_eval 2 (by decide)];rfl
  have F:(fun r:ℝ=>dResidual g t s r)=fun r=>z r*(K1 g t r*K0 g r s)-z r*(g^2*t*r/8):=by
    funext r;unfold dResidual;ring
  have I:=integral_sub (Kd_integrable g t s) L
  try simp only [Pi.sub_apply] at I
  rw [F,I,E]
  unfold Kd;ring
theorem Kd_leading (g t s:ℝ):
    |Kd g t s-g^4*t*moment 2|≤8*g^6*|t| *((t^2/6+s^2/8)*moment 2+(7/24)*moment 4):=by
  have E:∀ᵐ r:ℝ ∂volume.restrict (Ioi 0),‖dResidual g t s r‖≤dMajor g t s r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R;exact d_residual_bound g t s R
  have J:=norm_integral_le_of_norm_le (d_major_L1 g t s) E
  rw [Real.norm_eq_abs] at J
  have K:(∫r in Ioi (0:ℝ),dMajor g t s r)=(g^4*|t|)*((t^2/6+s^2/8)*moment 2+(7/24)*moment 4):=by
    unfold dMajor
    have A:=integral_add ((bose_L1 2 (by decide)).const_mul (t^2/6+s^2/8)) ((bose_L1 4 (by decide)).const_mul (7/24))
    try simp only [Pi.add_apply] at A
    rw [integral_const_mul,A,
      integral_const_mul,integral_const_mul,bose_eval 2 (by decide),bose_eval 4 (by decide)];rfl
  rw [K] at J
  rw [actual_d_residual,abs_mul,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left J (show 0≤8*g^2 by positivity)).trans_eq (by ring)
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.Kd_leading

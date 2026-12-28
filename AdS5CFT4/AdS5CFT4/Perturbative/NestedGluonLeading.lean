import AdS5CFT4.Perturbative.NestedGluonKernel

/-! Actual small-g nesting coefficient and the same-order but
numerically distinct dressing coefficient. The distinction
originates in the genuine intermediate Fermi vs Bose moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF

def nResidual (g t s r:ℝ):ℝ:=r*fermi r*(K1 g t r*K0 g r s-g^2*t*r/8)
def nMajor (g t s r:ℝ):ℝ:=(g^4*|t|)*((t^2/6+s^2/8)*(r^2*fermi r)+(7/24)*(r^4*fermi r))

theorem nMajor_L1(g t s:ℝ):IntegrableOn (nMajor g t s) (Ioi 0):=by
  unfold nMajor
  exact (((fermi_weight_L1 2).const_mul _).add ((fermi_weight_L1 4).const_mul _)).const_mul _

theorem nResidual_bound(g t s:ℝ){r:ℝ}(R:0<r):
    ‖nResidual g t s r‖≤nMajor g t s r:=by
  unfold nResidual
  have P:0≤r*fermi r:=mul_nonneg R.le (by unfold fermi;positivity)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg P]
  calc _≤r*fermi r*(g^4*|t*r| *((t^2+r^2)/6+(r^2+s^2)/8)):=mul_le_mul_of_nonneg_left (odd_even_product _ _ _ _) P
       _=_:=by unfold nMajor;rw [abs_mul,abs_of_nonneg R.le];ring

theorem Kn_actual_residual(g t s:ℝ):
    Kn g t s-g^4*t/2*fMoment 2=4*g^2*(∫r in Ioi (0:ℝ),nResidual g t s r):=by
  have E:(fun r:ℝ=>r*fermi r*(g^2*t*r/8))=fun r=>(g^2*t/8)*(r^2*fermi r):=by funext r;ring
  have L:IntegrableOn (fun r=>r*fermi r*(g^2*t*r/8)) (Ioi (0:ℝ)):=by rw [E];exact (fermi_weight_L1 2).const_mul _
  have J:(∫r in Ioi (0:ℝ),r*fermi r*(g^2*t*r/8))=(g^2*t/8)*fMoment 2:=by
    rw [E,integral_const_mul];rfl
  have F:nResidual g t s=fun r=>r*fermi r*(K1 g t r*K0 g r s)-r*fermi r*(g^2*t*r/8):=by funext r;unfold nResidual;ring
  have A:=integral_sub (Kn_integrable g t s) L
  change (∫r in Ioi (0:ℝ),r*fermi r*(K1 g t r*K0 g r s)-r*fermi r*(g^2*t*r/8))=_ at A
  rw [F,A,J]
  unfold Kn
  ring

theorem Kn_leading(g t s:ℝ):
    |Kn g t s-g^4*t/2*fMoment 2|≤
      4*g^6*|t| *((t^2/6+s^2/8)*fMoment 2+(7/24)*fMoment 4):=by
  have E:∀ᵐ r:ℝ ∂volume.restrict (Ioi 0),‖nResidual g t s r‖≤nMajor g t s r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    exact nResidual_bound g t s R
  have J:=norm_integral_le_of_norm_le (nMajor_L1 g t s) E
  rw [Real.norm_eq_abs] at J
  have K:(∫r in Ioi (0:ℝ),nMajor g t s r)=(g^4*|t|)*((t^2/6+s^2/8)*fMoment 2+(7/24)*fMoment 4):=by
    unfold nMajor
    have F:=integral_add ((fermi_weight_L1 2).const_mul (t^2/6+s^2/8)) ((fermi_weight_L1 4).const_mul (7/24))
    change (∫r in Ioi (0:ℝ),(t^2/6+s^2/8)*(r^2*fermi r)+(7/24)*(r^4*fermi r))=_ at F
    rw [integral_const_mul,F,integral_const_mul,integral_const_mul]
    rfl
  rw [K] at J
  rw [Kn_actual_residual,abs_mul,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left J (by positivity)).trans_eq (by ring)

theorem nesting_dressing_leading_ratio:(1/2)*fMoment 2=(3/8)*moment 2:=by
  rw [fMoment_two]
  norm_num [moment]
  ring

#print axioms Kn_leading
#print axioms nesting_dressing_leading_ratio
end AdS5CFT4.Perturbative.NestedGluon

import AdS5CFT4.Perturbative.BESBoseMoments
import AdS5CFT4.Perturbative.BESBesselBounds
/-! # Independent controlled weak expansion of the actual first BES coefficient.
Bajnok--Janik and Lukowski, arXiv:0906.4062 (29), give
c₂₃(g)=4∫₀∞J₁(2gt)J₂(2gt)/(t(exp t−1)) dt. That selected physical
integral is an input; we do not solve the scalar bootstrap. The exact
ordinary Bessel Fourier kernels, global remainder bound, and positive
Bose Gamma moments yield both ζ(3) and ζ(5) coefficients with an explicit
integrable remainder. No expansion under an unbounded integral without
a bound is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
theorem product_second (x:ℝ):
    |j1Scaled x*j2Scaled x-(1/2-5*x^2/12)|≤(7/6)*x^4:=by
  have A:|(j1Scaled x-(1-x^2/2))*j2Scaled x|≤(1/3)*x^4:=by
    rw [abs_mul]
    calc _≤((2/3)*x^4)*(1/2):=mul_le_mul (j1_second x) (j2_bound x) (abs_nonneg _) (by positivity)
         _=_:=by ring
  have B:=j2_second x
  have C:|(-x^2/2)*(j2Scaled x-1/2)|≤x^4/2:=by
    rw [abs_mul,abs_of_nonpos (by nlinarith [sq_nonneg x]),show -(-x^2/2)=x^2/2 by ring]
    calc _≤(x^2/2)*x^2:=mul_le_mul_of_nonneg_left (j2_deficit x) (by positivity)
         _=_:=by ring
  have E:j1Scaled x*j2Scaled x-(1/2-5*x^2/12)=
      ((j1Scaled x-(1-x^2/2))*j2Scaled x+(j2Scaled x-(1/2-x^2/6)))+(-x^2/2)*(j2Scaled x-1/2):=by ring
  rw [E]
  let a:ℝ:=(j1Scaled x-(1-x^2/2))*j2Scaled x
  let b:ℝ:=j2Scaled x-(1/2-x^2/6)
  let c:ℝ:=(-x^2/2)*(j2Scaled x-1/2)
  change |a+b+c|≤(7/6)*x^4
  calc |a+b+c|≤|a+b|+|c|:=abs_add_le (a+b) c
       _≤|a|+|b|+|c|:=add_le_add (abs_add_le a b) le_rfl
       _≤(1/3)*x^4+(1/3)*x^4+x^4/2:=add_le_add (add_le_add A B) C
       _=_:=by ring
def scaledKernel (g t:ℝ):ℝ:=boseMoment 2 t*j1Scaled (g*t)*j2Scaled (g*t)
def actualC23 (g:ℝ):ℝ:=4*(∫t in Ioi (0:ℝ),bessel1 (g*t)*bessel2 (g*t)/(t*(Real.exp t-1)))
def scaledC23 (g:ℝ):ℝ:=4*(∫t in Ioi (0:ℝ),scaledKernel g t)
theorem scaled_meas (g:ℝ):Measurable (scaledKernel g):=by
  unfold scaledKernel
  have A:Measurable (boseMoment 2):=by unfold boseMoment;fun_prop
  exact (A.mul (continuous_j1.measurable.comp (measurable_const.mul measurable_id))).mul
    (continuous_j2.measurable.comp (measurable_const.mul measurable_id))
theorem scaled_L1 (g:ℝ):IntegrableOn (scaledKernel g) (Ioi (0:ℝ)):=by
  apply ((bose_L1 2 (by decide)).const_mul (1/2)).mono' (scaled_meas g).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  unfold scaledKernel
  have P:=bose_nonneg 2 T
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg P]
  calc _≤(boseMoment 2 t*1)*(1/2):=mul_le_mul (mul_le_mul_of_nonneg_left (j1_bound (g*t)) P) (j2_bound (g*t)) (abs_nonneg _) (by positivity)
       _=_:=by ring
theorem integral_scaling (g:ℝ):actualC23 g=g^3*scaledC23 g:=by
  unfold actualC23 scaledC23
  have E:(∫t in Ioi (0:ℝ),bessel1 (g*t)*bessel2 (g*t)/(t*(exp t-1)))=
      ∫t in Ioi (0:ℝ),g^3*scaledKernel g t:=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro t T
    dsimp only
    have P:Real.exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'
    rw [bessel1_poisson,bessel2_poisson];unfold scaledKernel boseMoment
    field_simp [(show 0<t from T).ne',P] <;>ring
  rw [E,integral_const_mul];ring
def residualKernel (g t:ℝ):ℝ:=scaledKernel g t-(1/2*boseMoment 2 t-5/12*g^2*boseMoment 4 t)
theorem residual_L1 (g:ℝ):IntegrableOn (residualKernel g) (Ioi (0:ℝ)):=by
  exact (scaled_L1 g).sub (((bose_L1 2 (by decide)).const_mul (1/2)).sub ((bose_L1 4 (by decide)).const_mul (5/12*g^2)))
theorem residual_bound (g:ℝ) {t:ℝ} (T:0<t):
    |residualKernel g t|≤(7/6)*g^4*boseMoment 6 t:=by
  have Q:residualKernel g t=boseMoment 2 t*(j1Scaled (g*t)*j2Scaled (g*t)-(1/2-5*(g*t)^2/12)):=by
    unfold residualKernel scaledKernel boseMoment;field_simp <;>ring
  rw [Q,abs_mul,abs_of_nonneg (bose_nonneg 2 T)]
  calc _≤boseMoment 2 t*((7/6)*(g*t)^4):=mul_le_mul_of_nonneg_left (product_second (g*t)) (bose_nonneg 2 T)
       _=_:=by unfold boseMoment;field_simp <;>ring
theorem residual_integral (g:ℝ):
    4*(∫t in Ioi (0:ℝ),residualKernel g t)=scaledC23 g-(4*zeta 3-40*g^2*zeta 5):=by
  have I:=integral_sub (scaled_L1 g) (((bose_L1 2 (by decide)).const_mul (1/2)).sub ((bose_L1 4 (by decide)).const_mul (5/12*g^2)))
  have J:=integral_sub ((bose_L1 2 (by decide)).const_mul (1/2)) ((bose_L1 4 (by decide)).const_mul (5/12*g^2))
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at I J
  unfold residualKernel
  rw [I,J,integral_const_mul,integral_const_mul,bose_eval 2 (by decide),bose_eval 4 (by decide)]
  unfold scaledC23;norm_num;ring
theorem controlled_scaled_dressing (g:ℝ):
    |scaledC23 g-(4*zeta 3-40*g^2*zeta 5)|≤3360*g^4*zeta 7:=by
  have M:IntegrableOn (fun t=>(7/6)*g^4*boseMoment 6 t) (Ioi (0:ℝ)):=(bose_L1 6 (by decide)).const_mul _
  have B:∀ᵐ t:ℝ ∂(volume.restrict (Ioi 0)),‖residualKernel g t‖≤(7/6)*g^4*boseMoment 6 t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    simpa only [Real.norm_eq_abs] using residual_bound g T
  have J:=norm_integral_le_of_norm_le M B
  rw [Real.norm_eq_abs,integral_const_mul,bose_eval 6 (by decide)] at J
  rw [←residual_integral,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  norm_num at J
  nlinarith
theorem actual_first_two (g:ℝ) (G:g≠0):
    |actualC23 g/g^3-(4*zeta 3-40*g^2*zeta 5)|≤3360*g^4*zeta 7:=by
  rw [integral_scaling,mul_div_cancel_left₀ _ (pow_ne_zero _ G)]
  exact controlled_scaled_dressing g
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.actual_first_two

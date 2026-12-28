import AdS5CFT4.Perturbative.BESCuspKernels
/-! # Global polynomial error bounds for actual BES even/odd kernels.
The lowest even moment is 1/2 and the first odd term g²ts/4.
The next-order errors are controlled on all real t,s, so arbitrary
thermal tails can be handled rather than assuming a compact momentum
region. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
theorem even_product_bound (x y:ℝ):
    |bessel0 x*bessel0 y-1|≤2*(x^2+y^2):=by
  rw [show bessel0 x*bessel0 y-1=(bessel0 x-1)*bessel0 y+(bessel0 y-1) by ring]
  calc _≤|(bessel0 x-1)*bessel0 y|+|bessel0 y-1|:=abs_add_le _ _
       _≤(2*x^2)*1+2*y^2:=by
         rw [abs_mul];exact add_le_add (mul_le_mul (bessel0_deficit x) (bessel0_bound y) (abs_nonneg _) (by positivity)) (bessel0_deficit y)
       _=_:=by ring
theorem odd_product_bound (x y:ℝ):
    |bessel1 x*bessel1 y-x*y|≤2* |x*y| *(x^2+y^2):=by
  rw [bessel1_poisson,bessel1_poisson,show x*j1Scaled x*(y*j1Scaled y)-x*y=
    (x*y)*((j1Scaled x-1)*j1Scaled y+(j1Scaled y-1)) by ring,abs_mul]
  have E:|(j1Scaled x-1)*j1Scaled y+(j1Scaled y-1)|≤2*(x^2+y^2):=by
    calc _≤|(j1Scaled x-1)*j1Scaled y|+|j1Scaled y-1|:=abs_add_le _ _
         _≤(2*x^2)*1+2*y^2:=by rw [abs_mul];exact add_le_add (mul_le_mul (j1_deficit x) (j1_bound y) (abs_nonneg _) (by positivity)) (j1_deficit y)
         _=_:=by ring
  calc _≤|x*y| *(2*(x^2+y^2)):=mul_le_mul_of_nonneg_left E (abs_nonneg _)
       _=_:=by ring
theorem K0_deficit (g t s:ℝ):|K0 g t s-1/2|≤g^2*(t^2+s^2)/2:=by
  have C:Continuous (fun r:ℝ=>r*bessel0 (g*r*t)*bessel0 (g*r*s)):=
    (continuous_id.mul (continuous_bessel0.comp (by fun_prop))).mul (continuous_bessel0.comp (by fun_prop))
  have D:Continuous (fun r:ℝ=>r*(bessel0 (g*r*t)*bessel0 (g*r*s)-1)):=
    continuous_id.mul (((continuous_bessel0.comp (by fun_prop)).mul (continuous_bessel0.comp (by fun_prop))).sub continuous_const)
  have E:K0 g t s-1/2=∫r in (0:ℝ)..1,r*(bessel0 (g*r*t)*bessel0 (g*r*s)-1):=by
    unfold K0
    rw [show (1/2:ℝ)=∫r in (0:ℝ)..1,r by norm_num [integral_id],←intervalIntegral.integral_sub (C.intervalIntegrable _ _) ((show Continuous (fun r:ℝ=>r) from continuous_id).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr;intro r _;ring
  rw [E]
  have H:=weighted_abs _ D 3 (2*g^2*(t^2+s^2)) (fun r R=>by
    rw [abs_mul,abs_of_nonneg R.1]
    calc _≤r*(2*((g*r*t)^2+(g*r*s)^2)):=mul_le_mul_of_nonneg_left (even_product_bound _ _) R.1
         _=_:=by ring)
  convert H using 1 <;>ring
theorem K1_second (g t s:ℝ):
    |K1 g t s-g^2*t*s/4|≤g^4* |t*s| *(t^2+s^2)/3:=by
  have C:Continuous (fun r:ℝ=>r*bessel1 (g*r*t)*bessel1 (g*r*s)):=
    (continuous_id.mul (continuous_bessel1.comp (by fun_prop))).mul (continuous_bessel1.comp (by fun_prop))
  have P:Continuous (fun r:ℝ=>g^2*t*s*r^3):=by fun_prop
  have C0:Continuous (fun r:ℝ=>(g*r*t)*(g*r*s)):=by fun_prop
  have D:Continuous (fun r:ℝ=>r*(bessel1 (g*r*t)*bessel1 (g*r*s)-(g*r*t)*(g*r*s))):=
    continuous_id.mul (((continuous_bessel1.comp (by fun_prop)).mul (continuous_bessel1.comp (by fun_prop))).sub C0)
  have P0:(∫r in (0:ℝ)..1,g^2*t*s*r^3)=g^2*t*s/4:=by rw [intervalIntegral.integral_const_mul,integral_pow];norm_num;ring
  have E:K1 g t s-g^2*t*s/4=∫r in (0:ℝ)..1,r*(bessel1 (g*r*t)*bessel1 (g*r*s)-(g*r*t)*(g*r*s)):=by
    unfold K1;rw [←P0,←intervalIntegral.integral_sub (C.intervalIntegrable _ _) (P.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr;intro r _;ring
  rw [E]
  have H:=weighted_abs _ D 5 (2*g^4* |t*s| *(t^2+s^2)) (fun r R=>by
    rw [abs_mul,abs_of_nonneg R.1]
    calc _≤r*(2* |(g*r*t)*(g*r*s)| *((g*r*t)^2+(g*r*s)^2)):=mul_le_mul_of_nonneg_left (odd_product_bound _ _) R.1
         _=_:=by simp only [abs_mul,abs_of_nonneg R.1];ring_nf;simp only [sq_abs] <;>ring)
  convert H using 1 <;>ring
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.K0_deficit
#print axioms AdS5CFT4.Perturbative.BES.Cusp.K1_second

import AdS5CFT4.Perturbative.GKPScalarFiniteGAbsolute

/-! Quantified regularity at the zero endpoint of the actual finite-g
BES solution, for the ultraviolet scalar-hole energy and momentum.
The orientation of the density is kept distinct for E and p. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false

theorem K0_first_edge(g t s:ℝ):|K0 g t s-K0 g 0 s|≤2*|g| *|t|/3:=by
  have A:Continuous (fun r:ℝ=>r*bessel0 (g*r*t)*bessel0 (g*r*s)):=
    (continuous_id.mul (continuous_bessel0.comp (by fun_prop))).mul (continuous_bessel0.comp (by fun_prop))
  have B:Continuous (fun r:ℝ=>r*bessel0 (g*r*s)):=continuous_id.mul (continuous_bessel0.comp (by fun_prop))
  have C:Continuous (fun r:ℝ=>r*(bessel0 (g*r*t)-1)*bessel0 (g*r*s)):=
    (continuous_id.mul ((continuous_bessel0.comp (by fun_prop)).sub continuous_const)).mul
      (continuous_bessel0.comp (by fun_prop))
  have Q:K0 g t s-K0 g 0 s=∫r in (0:ℝ)..1,r*(bessel0 (g*r*t)-1)*bessel0 (g*r*s):=by
    unfold K0
    simp only [mul_zero,bessel0_zero,mul_one]
    rw [←intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [Q]
  have T:=weighted_abs _ C 2 (2*|g| *|t|) (fun r R=>by
    rw [abs_mul,abs_mul,abs_of_nonneg R.1]
    calc
      _≤r*(2*|g*r*t|)*1:=mul_le_mul
        (mul_le_mul_of_nonneg_left (J0_linear_deficit _) R.1) (bessel0_bound _) (abs_nonneg _) (mul_nonneg R.1 (mul_nonneg (by norm_num) (abs_nonneg _)))
      _=_:=by rw [abs_mul,abs_mul,abs_of_nonneg R.1];ring)
  norm_num at T
  exact T

theorem K1_first_edge(g t s:ℝ):|K1 g t s|≤|g| *|t|/3:=by
  unfold K1
  have C:Continuous (fun r:ℝ=>r*bessel1 (g*r*t)*bessel1 (g*r*s)):=
    (continuous_id.mul (continuous_bessel1.comp (by fun_prop))).mul (continuous_bessel1.comp (by fun_prop))
  have T:=weighted_abs _ C 2 (|g| *|t|) (fun r R=>by
    rw [abs_mul,abs_mul,abs_of_nonneg R.1]
    calc
      _≤r*|g*r*t| *1:=mul_le_mul
        (mul_le_mul_of_nonneg_left (bessel1_small _) R.1) (bessel1_bound _) (abs_nonneg _) (mul_nonneg R.1 (abs_nonneg _))
      _=_:=by rw [abs_mul,abs_mul,abs_of_nonneg R.1];ring)
  norm_num at T
  exact T

def zeroKernelCap(g:ℝ):ℝ:=|g|+g^4*moment 2

theorem abs_three_bound (a b c A B C:ℝ)(hA:|a|≤A)(hB:|b|≤B)(hC:|c|≤C):
    |a+b+c|≤A+B+C:=by
  have T:=abs_add_le a b
  have U:=abs_add_le (a+b) c
  linarith

set_option backward.isDefEq.respectTransparency true in
theorem true_kernel_edge(g t s:ℝ):|Kfull g t s-Kfull g 0 s|≤zeroKernelCap g*|t|:=by
  have E:Kfull g t s-Kfull g 0 s=(K0 g t s-K0 g 0 s)+K1 g t s+Kd g t s:=by
    simp only [Kfull,Kmain,K1_zero_left,Kd_zero_left,add_zero];ring
  have H:=abs_three_bound (K0 g t s-K0 g 0 s) (K1 g t s) (Kd g t s)
    (2*|g| * |t|/3) (|g| * |t|/3) (g^4*|t| *moment 2)
    (K0_first_edge g t s) (K1_first_edge g t s) (Kd_small g t s)
  rw [←E] at H
  convert H using 1
  unfold zeroKernelCap
  ring

def zeroVacuumCap(g:ℝ):ℝ:=zeroKernelCap g*(1+4*g^2*‖physicalQuotient g‖*moment 1)

theorem true_vacuum_edge(g t:ℝ):|physicalQuotient g t-physicalQuotient g 0|≤zeroVacuumCap g*|t|:=by
  have Q:thermalApply (fullKernel g) (physicalQuotient g) t-
         thermalApply (fullKernel g) (physicalQuotient g) 0=
       ∫s in Ioi (0:ℝ),z s*((Kfull g t s-Kfull g 0 s)*physicalQuotient g s):=by
    unfold thermalApply
    rw [←integral_sub (apply_L1 (fullKernel g) (physicalQuotient g) t)
      (apply_L1 (fullKernel g) (physicalQuotient g) 0)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    change z s*(Kfull g t s*physicalQuotient g s)-z s*(Kfull g 0 s*physicalQuotient g s)=_
    ring
  have T:=thermal_bound (f:=fun s=>(Kfull g t s-Kfull g 0 s)*physicalQuotient g s)
    (zeroKernelCap g*|t| *‖physicalQuotient g‖) (fun s=>by
      rw [abs_mul]
      have A:|physicalQuotient g s|≤‖physicalQuotient g‖:=by simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm s
      exact mul_le_mul (true_kernel_edge _ _ _) A (abs_nonneg _) ((abs_nonneg (Kfull g t s-Kfull g 0 s)).trans (true_kernel_edge g t s)))
  rw [←Q] at T
  have A:physicalQuotient g t-physicalQuotient g 0=Kfull g t 0-Kfull g 0 0-
    4*g^2*(thermalApply (fullKernel g) (physicalQuotient g) t-thermalApply (fullKernel g) (physicalQuotient g) 0):=by
    rw [physicalQuotient_spec g t,physicalQuotient_spec g 0]
    ring
  rw [A]
  calc
    _≤|Kfull g t 0-Kfull g 0 0|+
        |4*g^2*(thermalApply (fullKernel g) (physicalQuotient g) t-thermalApply (fullKernel g) (physicalQuotient g) 0)|:=abs_sub _ _
    _≤zeroKernelCap g*|t|+4*g^2*(zeroKernelCap g*|t| *‖physicalQuotient g‖*moment 1):=by
      rw [abs_mul,abs_of_nonneg (show 0≤4*g^2 by positivity)]
      exact add_le_add (true_kernel_edge _ _ _) (mul_le_mul_of_nonneg_left T (by positivity))
    _=_:=by unfold zeroVacuumCap;ring

#print axioms true_vacuum_edge
end AdS5CFT4.Perturbative.BES.Cusp

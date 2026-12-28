import AdS5CFT4.Perturbative.BESCuspFredholm
import Mathlib.NumberTheory.ZetaValues
/-! # First two coefficients of the actual small-coupling BES solution.
The full kernel includes the doubled dressing convolution. An explicit
weighted integral error controls the two-loop expansion without
assuming uniform Taylor expansion in the unbounded momentum variable.
The high-spin scaling identification f(g)=16g² σ̂(0) is the BES input
hep-th/0610251v2 (2.5), not a proof of all-loop SYM. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
theorem moment_one_pi:moment 1=π^2/6:=by
  have E:HasSum (zTerm 2) (π^2/6):=by
    have Z:zTerm 2=(fun n:ℕ=>((↑n+1:ℝ)^2)⁻¹):=by funext n;unfold zTerm;rw [one_div]
    rw [Z]
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have J:moment 1=zeta 2:=by unfold moment;norm_num
  rw [J];exact (zetaSum (s:=2) (by decide)).unique E
theorem K1_zero_right (g t:ℝ):K1 g t 0=0:=by simp [K1,bessel1_zero]
theorem Kfull_left (g t:ℝ):Kfull g 0 t=K0 g 0 t:=by simp [Kfull,Kmain,K1_zero_left,Kd_zero_left]
theorem potential_deficit (g t:ℝ):
    |(fullKernel g).run t 0-1/2|≤g^2*t^2/2+g^4*|t| *moment 2:=by
  change |Kfull g t 0-1/2|≤_
  unfold Kfull Kmain;rw [K1_zero_right,add_zero,show K0 g t 0+Kd g t 0-1/2=(K0 g t 0-1/2)+Kd g t 0 by ring]
  calc _≤|K0 g t 0-1/2|+|Kd g t 0|:=abs_add_le _ _
       _≤_:=add_le_add (by simpa using K0_deficit g t 0) (Kd_small _ _ _)
theorem solve_local_deficit (g:ℝ) (H:contraction g (fullKernel g)<1) (t:ℝ):
    |solve g (fullKernel g) H t-1/2|≤
      g^2*t^2/2+g^4*|t| *moment 2+contraction g (fullKernel g)*‖solve g (fullKernel g) H‖:=by
  rw [solve_integral_equation]
  calc _=|((fullKernel g).run t 0-1/2)+ -(4*g^2*thermalApply (fullKernel g) (solve g (fullKernel g) H) t)|:=by congr 1;ring
       _≤|(fullKernel g).run t 0-1/2|+|-(4*g^2*thermalApply (fullKernel g) (solve g (fullKernel g) H) t)|:=abs_add_le _ _
       _≤_:=by
         apply add_le_add (potential_deficit _ _)
         rw [abs_neg,abs_mul,abs_of_nonneg (by positivity)]
         have E:=apply_bound (fullKernel g) (solve g (fullKernel g) H) t
         unfold contraction
         exact (mul_le_mul_of_nonneg_left E (show 0≤4*g^2 by positivity)).trans_eq (by ring)
theorem integrand_deficit (g:ℝ) (H:contraction g (fullKernel g)<1) (t:ℝ):
    |(fullKernel g).run 0 t*solve g (fullKernel g) H t-1/4|≤
      g^2*t^2/2+g^4*|t| *moment 2/2+contraction g (fullKernel g)*‖solve g (fullKernel g) H‖/2:=by
  let F:=solve g (fullKernel g) H
  change |Kfull g 0 t*F t-1/4|≤_
  rw [Kfull_left,show K0 g 0 t*F t-1/4=K0 g 0 t*(F t-1/2)+(K0 g 0 t-1/2)/2 by ring]
  calc _≤|K0 g 0 t*(F t-1/2)|+|(K0 g 0 t-1/2)/2|:=abs_add_le _ _
       _≤(1/2)*(g^2*t^2/2+g^4*|t| *moment 2+contraction g (fullKernel g)*‖F‖)+(g^2*t^2/2)/2:=by
         rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
         apply add_le_add
         · exact mul_le_mul (K0_bound _ _ _) (solve_local_deficit _ H _) (abs_nonneg _) (by norm_num)
         · exact div_le_div_of_nonneg_right (by simpa using K0_deficit g 0 t) (by norm_num)
       _=_:=by ring
def errorIntegrand (g:ℝ) (H:contraction g (fullKernel g)<1) (t:ℝ):ℝ:=
  z t*((fullKernel g).run 0 t*solve g (fullKernel g) H t-1/4)
def errorMajor (g:ℝ) (H:contraction g (fullKernel g)<1) (t:ℝ):ℝ:=
  (g^2/2)*boseMoment 3 t+(g^4*moment 2/2)*boseMoment 2 t+
    (contraction g (fullKernel g)*‖solve g (fullKernel g) H‖/2)*z t
theorem error_major_L1 (g:ℝ) (H:contraction g (fullKernel g)<1):
    IntegrableOn (errorMajor g H) (Ioi (0:ℝ)):=by
  unfold errorMajor
  exact (((bose_L1 3 (by decide)).const_mul _).add ((bose_L1 2 (by decide)).const_mul _)).add (z_L1.const_mul _)
theorem error_bound (g:ℝ) (H:contraction g (fullKernel g)<1) {t:ℝ} (T:0<t):
    ‖errorIntegrand g H t‖≤errorMajor g H t:=by
  unfold errorIntegrand;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos T)]
  calc _≤z t*(g^2*t^2/2+g^4*|t| *moment 2/2+contraction g (fullKernel g)*‖solve g (fullKernel g) H‖/2):=
      mul_le_mul_of_nonneg_left (integrand_deficit g H t) (z_pos T)
       _=_:=by
         unfold errorMajor
         rw [abs_of_nonneg T.le,←thermal_power 2,←show z t*t=boseMoment 2 t by simpa using thermal_power 1 t]
         ring
theorem thermal_deficit (g:ℝ) (H:contraction g (fullKernel g)<1):
    |thermalApply (fullKernel g) (solve g (fullKernel g) H) 0-moment 1/4|≤
      g^2*moment 3/2+g^4*(moment 2)^2/2+
      contraction g (fullKernel g)*‖solve g (fullKernel g) H‖*moment 1/2:=by
  have J:∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),‖errorIntegrand g H t‖≤errorMajor g H t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact error_bound g H T
  have E:=norm_integral_le_of_norm_le (error_major_L1 g H) J
  rw [Real.norm_eq_abs] at E
  have L:(∫t in Ioi (0:ℝ),errorIntegrand g H t)=
      thermalApply (fullKernel g) (solve g (fullKernel g) H) 0-moment 1/4:=by
    unfold errorIntegrand thermalApply
    have F:(fun t:ℝ=>z t*((fullKernel g).run 0 t*solve g (fullKernel g) H t-1/4))=
      fun t=>z t*((fullKernel g).run 0 t*solve g (fullKernel g) H t)-(1/4)*z t:=by funext t;ring
    rw [F,integral_sub (apply_L1 _ _ _) (z_L1.const_mul (1/4)),integral_const_mul,z_int];ring
  have R:(∫t in Ioi (0:ℝ),errorMajor g H t)=
      g^2*moment 3/2+g^4*(moment 2)^2/2+
      contraction g (fullKernel g)*‖solve g (fullKernel g) H‖*moment 1/2:=by
    unfold errorMajor
    have A:=integral_add (((bose_L1 3 (by decide)).const_mul (g^2/2)).add ((bose_L1 2 (by decide)).const_mul (g^4*moment 2/2)))
      (z_L1.const_mul (contraction g (fullKernel g)*‖solve g (fullKernel g) H‖/2))
    have B:=integral_add ((bose_L1 3 (by decide)).const_mul (g^2/2)) ((bose_L1 2 (by decide)).const_mul (g^4*moment 2/2))
    simp only [Pi.add_apply] at A B
    rw [A,B,integral_const_mul,integral_const_mul,integral_const_mul,z_int,bose_eval 3 (by decide),bose_eval 2 (by decide)]
    unfold moment;ring
  rwa [L,R] at E
def cusp (g:ℝ) (H:contraction g (fullKernel g)<1):ℝ:=16*g^2*solve g (fullKernel g) H 0
theorem actual_two_loop (g:ℝ) (H:contraction g (fullKernel g)<1):
    |cusp g H-(8*g^2-(8*π^2/3)*g^4)|≤
      64*g^4*(g^2*moment 3/2+g^4*(moment 2)^2/2+
        contraction g (fullKernel g)*((fullKernel g).cap/(1-contraction g (fullKernel g)))*moment 1/2):=by
  have E:cusp g H-(8*g^2-(8*π^2/3)*g^4)= -(64*g^4)*(thermalApply (fullKernel g) (solve g (fullKernel g) H) 0-moment 1/4):=by
    unfold cusp;rw [solve_integral_equation,show (fullKernel g).run 0 0=1/2 from Kfull_zero_zero g,moment_one_pi];ring
  rw [E,abs_mul,abs_neg,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (thermal_deficit _ H).trans
  have C:0≤contraction g (fullKernel g):=by unfold contraction;positivity [(fullKernel g).nonneg,(moment_pos 1 (by decide)).le]
  have M:0≤moment 1:=(moment_pos 1 (by decide)).le
  have N:=solve_norm g (fullKernel g) H
  gcongr
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_two_loop

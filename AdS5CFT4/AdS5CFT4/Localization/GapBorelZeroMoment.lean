import AdS5CFT4.Localization.GapBorelZeroMomentBase
import AdS5CFT4.Localization.GapBorelVertical
/-! # Independent all-rank vanishing inverse-square-root moment
Every positive iteration h of the true rational Gaussian integration
by parts generator integrates to zero in the t^(−1/2) measure.
The original Hermite collision zero removes h=0, giving the actual
zero-cost horizontal Poisson moment of the generated rank kernel.
No Jacobi equality or assumed modular identity enters.
-/
noncomputable section
open Real MeasureTheory Finset Set Polynomial
namespace AdS5CFT4.Localization.GapBorel
open JointHermite

theorem K_no_gauss_int(h n m:ℕ)(H:n ≤ m):Integrable (fun r:ℝ↦K h n m (r^2)):=by
  apply ((shell_int n m H).const_mul (boundC h n m)).mono'
    ((K_measurable h n m).comp (by fun_prop)).aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_eq_abs]
  exact K_abs h n m (sq_nonneg r)

theorem K_zero_step(h n m:ℕ)(H:n ≤ m):
    (∫r:ℝ,K (h+1) n m (r^2))=
      ((h:ℝ)+n+1/2)*(∫r:ℝ,K h n m (r^2))-
      (m+1:ℝ)*(∫r:ℝ,K h (n+1) (m+1) (r^2)):=by
  let f:=fun r:ℝ↦((h:ℝ)+n+1/2)*K h n m (r^2)
  let g:=fun r:ℝ↦(m+1:ℝ)*K h (n+1) (m+1) (r^2)
  have A:Integrable f:=(K_no_gauss_int h n m H).const_mul _
  have B:Integrable g:=(K_no_gauss_int h (n+1) (m+1) (by omega)).const_mul _
  change (∫r,f r-g r)=_
  rw [integral_sub A B]
  unfold f g
  rw [integral_const_mul,integral_const_mul]

theorem positive_iterate_zero(h n m:ℕ)(H:n ≤ m):
    (∫r:ℝ,K (h+1) n m (r^2))=0:=by
  induction h generalizing n m with
  | zero=>
    rw [K_zero_step 0 n m H]
    change ((0:ℝ)+n+1/2)*(∫r:ℝ,shell n m (r^2))-
      (m+1:ℝ)*(∫r:ℝ,shell (n+1) (m+1) (r^2))=0
    rw [zero_add,zero_recurrence n m H,sub_self]
  | succ h ih=>
    rw [K_zero_step (h+1) n m H,ih n m H,ih (n+1) (m+1) (by omega)]
    ring

theorem D_no_gauss_int(h:ℕ):Integrable (fun r:ℝ↦D h (r^2)):=
  (K_no_gauss_int h 1 3 (by decide)).sub (K_no_gauss_int h 2 3 (by decide))

theorem D_positive_zero(h:ℕ)(H:0<h):(∫r:ℝ,D h (r^2))=0:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero H.ne'
  unfold D
  rw [integral_sub (K_no_gauss_int _ 1 3 (by decide)) (K_no_gauss_int _ 2 3 (by decide)),
    positive_iterate_zero k 1 3 (by decide),positive_iterate_zero k 2 3 (by decide),sub_self]

theorem c_at_zero(n:ℕ):c n 0=0:=by
  unfold c
  rw [mul_zero,Polynomial.coeff_zero_eq_eval_zero,gap_polynomial_zero,zero_mul]

theorem generated_full_L1(n:ℕ):Integrable (fun r:ℝ↦generatedB n (r^2)):=
  (integrable_finsetSum _ (fun h _↦(D_no_gauss_int h).const_mul (c n h))).const_mul (3/2)

theorem actual_zero_r(n:ℕ):(∫r:ℝ,generatedB n (r^2))=0:=by
  unfold generatedB
  rw [integral_const_mul,integral_finsetSum _ (fun h _↦(D_no_gauss_int h).const_mul _)]
  simp_rw [integral_const_mul]
  have E:(∑h∈indices n,c n h*(∫r:ℝ,D h (r^2)))=0:=by
    apply sum_eq_zero
    intro h _
    by_cases H:h=0
    · subst h;rw [c_at_zero,zero_mul]
    · rw [D_positive_zero h (by omega),mul_zero]
  rw [E,mul_zero]

theorem actual_half_zero(n:ℕ):(∫t in Ioi (0:ℝ),generatedB n t/sqrt t)=0:=by
  have E:=positive_axis n 0
  simp only [generatedV,neg_zero,zero_mul,exp_zero,mul_one,DGWThreeIBP.e,one_mul] at E
  rw [E,actual_zero_r]

theorem half_integrable(n:ℕ):IntegrableOn (fun t:ℝ↦generatedB n t/sqrt t) (Ioi (0:ℝ)):=by
  apply (integrable_inv_one_add_sq.const_mul (kernelMass n)).integrableOn.mono'
    ((generated_measurable n).div (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  have T':0<t:=T.out
  have S:0<sqrt t:=sqrt_pos.2 T'
  have P:0<1+t:=by positivity
  rw [Real.norm_eq_abs]
  change |generatedB n t/sqrt t| ≤ kernelMass n*(1+t^2)⁻¹
  rw [abs_div,abs_of_pos S]
  calc
    _ ≤ (kernelMass n*t/(1+t)^3)/sqrt t:=div_le_div_of_nonneg_right (generated_bound n T'.le) S.le
    _=kernelMass n*(t/sqrt t)/(1+t)^3:=by ring
    _=kernelMass n*sqrt t/(1+t)^3:=by
      have E:t/sqrt t=sqrt t:= (div_eq_iff S.ne').2 (by nlinarith [sq_sqrt T'.le])
      rw [E]
    _ ≤ kernelMass n*(1+t)/(1+t)^3:=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (kernelMass_nonneg n)
      nlinarith [sq_sqrt T'.le,sq_nonneg (sqrt t-1/2)]
    _=kernelMass n/(1+t)^2:=by field_simp [P.ne'] <;>ring
    _ ≤ kernelMass n*(1+t^2)⁻¹:=by
      rw [←div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (kernelMass_nonneg n) (by positivity)
      nlinarith
#print axioms actual_half_zero
#print axioms half_integrable
end AdS5CFT4.Localization.GapBorel

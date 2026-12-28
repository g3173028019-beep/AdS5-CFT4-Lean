import AdS5CFT4.Localization.GapBorelBounds
/-! The generated kernel itself has a genuine positive-axis L¹ bound,
and every signed Laplace cell is absolutely convergent at positive
cost. This does not identify it with the complete Jacobi theta lift. -/
noncomputable section
open Real MeasureTheory Set Filter Finset
namespace AdS5CFT4.Localization.GapBorel
open DGWLattice

theorem K_measurable(h n m:ℕ):Measurable (K h n m):=by
  induction h generalizing n m with
  | zero=>rw [show K 0 n m=(fun t:ℝ↦t^n/(1+t)^(m+1)) by rfl];fun_prop
  | succ h ih=>
    change Measurable (fun t:ℝ↦((h:ℝ)+n+1/2)*K h n m t-(m+1:ℝ)*K h (n+1) (m+1) t)
    exact ((ih n m).const_mul _).sub ((ih (n+1) (m+1)).const_mul _)

theorem generated_measurable(n:ℕ):Measurable (generatedB n):=by
  unfold generatedB
  have H(h:ℕ):Measurable (fun t:ℝ↦c n h*D h t):=
    ((K_measurable h 1 3).sub (K_measurable h 2 3)).const_mul _
  exact (Finset.measurable_sum _ (fun h _↦H h)).const_mul _

theorem generated_L1(n:ℕ):IntegrableOn (generatedB n) (Ioi (0:ℝ)):=by
  apply (integrable_inv_one_add_sq.const_mul (kernelMass n)).integrableOn.mono'
    (generated_measurable n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  have T':0 ≤ t:=T.out.le
  rw [Real.norm_eq_abs]
  apply (generated_bound n T').trans
  have P:0<1+t:=by positivity
  calc kernelMass n*t/(1+t)^3 ≤ kernelMass n/(1+t)^2:=by
         apply (div_le_div_iff₀ (by positivity) (by positivity)).2
         nlinarith [mul_nonneg (kernelMass_nonneg n) (sq_nonneg (1+t))]
       _ ≤ kernelMass n*(1+t^2)⁻¹:=by
         rw [←div_eq_mul_inv]
         apply div_le_div_of_nonneg_left (kernelMass_nonneg _) (by positivity)
         nlinarith

theorem generated_linear(n:ℕ){t:ℝ}(T:0 ≤ t):
    |generatedB n t| ≤ kernelMass n*t:=by
  apply (generated_bound n T).trans
  exact div_le_self (mul_nonneg (kernelMass_nonneg _) T) (one_le_pow₀ (by linarith:1 ≤ 1+t))

theorem heat_integrable(n:ℕ){u:ℝ}(U:0<u):
    IntegrableOn (fun t↦generatedB n t*exp (-u*t)) (Ioi (0:ℝ)):=by
  apply ((gamma_i U).const_mul (kernelMass n)).mono'
    ((generated_measurable n).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  rw [Real.norm_eq_abs]
  change |generatedB n t*exp (-u*t)| ≤ kernelMass n*(t*exp (-u*t))
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (generated_linear n T.out.le) (exp_pos _).le).trans_eq (by ring)

theorem heat_bound(n:ℕ){u:ℝ}(U:0<u):
    |∫t in Ioi (0:ℝ),generatedB n t*exp (-u*t)| ≤ kernelMass n/u^2:=by
  apply (abs_integral_le_integral_abs).trans
  calc _ ≤ ∫t in Ioi (0:ℝ),kernelMass n*(t*exp (-u*t)):=by
        apply integral_mono_ae (heat_integrable n U).abs ((gamma_i U).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
        rw [abs_mul,abs_of_pos (exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (generated_linear n T.out.le) (exp_pos _).le).trans_eq (by ring)
       _=_:=by rw [integral_const_mul,igamma U];ring
#print axioms generated_L1
#print axioms heat_bound
end AdS5CFT4.Localization.GapBorel

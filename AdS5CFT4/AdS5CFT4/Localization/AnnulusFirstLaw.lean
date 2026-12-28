import AdS5CFT4.Localization.AnnulusRouthianRegular

/-! Integrated turning-parameter derivative with the moving UV
counterterm. The endpoint J(1)−J(0)=−1/s² cancels the derivative
of −1/s, so the physical first law follows without differentiating
the raw divergent area. -/
namespace AdS5CFT4.Localization.AnnulusRouthian
open Real Set Filter MeasureTheory AnnulusSaddle AnnulusLimits
open scoped Topology
noncomputable section

theorem integral_JU {s:ℝ} (S:s∈Ioo (0:ℝ) 1) :
    (∫u in Ioo (0:ℝ) 1,JU s u)= -1/s^2 := by
  have E:∀ᵐu ∂m,JU s u=rJet s u+κD s*yvel s u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u U
    rw [jet_eq S U,point_first_law S U]
    ring
  have I: Integrable (JU s) m:=((integral_R_deriv S).1.add ((y_i (Ioo_subset_Icc_self S)).const_mul (κD s))).congr (Filter.EventuallyEq.symm E)
  have J: IntervalIntegrable (JU s) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 I
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (J_cont_u S) (fun u U=>JU_deriv S U) J
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,(J_ends S).1,(J_ends S).2,sub_zero] at H
  exact H

theorem integral_jet {s:ℝ} (S:s∈Ioo (0:ℝ) 1) :
    (∫u in Ioo (0:ℝ) 1,rJet s u)= -1/s^2-κD s*halfSpan s := by
  have H:=calc
    (∫u in Ioo (0:ℝ) 1,JU s u)
        = ∫u in Ioo (0:ℝ) 1,rJet s u+κD s*yvel s u := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro u U;change JU s u=rJet s u+κD s*yvel s u
          rw [jet_eq S U,point_first_law S U];ring
    _ = (∫u in Ioo (0:ℝ) 1,rJet s u)+κD s*halfSpan s := by
          rw [integral_add (integral_R_deriv S).1 ((y_i (Ioo_subset_Icc_self S)).const_mul _),integral_const_mul,span_chart]
  rw [integral_JU S] at H
  linarith only [H]

theorem legendre_deriv {s:ℝ} (S:s∈Ioo (0:ℝ) 1) :
    HasDerivAt legendre (-κD s*halfSpan s) s := by
  have H:=((integral_R_deriv S).2.sub ((hasDerivAt_id' s).inv S.1.ne'))
  change HasDerivAt (fun t=>(∫u in Ioo (0:ℝ) 1,R t u)-t⁻¹) _ s at H
  have E:legendre =ᶠ[𝓝 s] (fun t=>(∫u in Ioo (0:ℝ) 1,R t u)-t⁻¹):=by
    filter_upwards [Ioo_mem_nhds S.1 S.2] with t T
    simpa only [one_div] using legendre_exact T
  convert H.congr_of_eventuallyEq E using 1
  rw [integral_jet S]
  field_simp [S.1.ne']
  ring

theorem area_first_law {s v:ℝ} (S:s∈Ioo (0:ℝ) 1)
    (V:HasDerivAt halfSpan v s) :
    HasDerivAt halfArea (kappa s*v) s := by
  have H:=(legendre_deriv S).add ((kappa_deriv S).mul V)
  have E:(legendre+kappa*halfSpan)=halfArea:=by
    funext t;change legendre t+kappa t*halfSpan t=halfArea t
    unfold legendre;ring
  rw [E] at H
  convert H using 1
  ring

#print axioms integral_jet
#print axioms legendre_deriv
#print axioms area_first_law
end
end AdS5CFT4.Localization.AnnulusRouthian

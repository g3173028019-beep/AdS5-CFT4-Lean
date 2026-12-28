import AdS5CFT4.Perturbative.BESCuspAllCouplingReadout
/-! # Uniform inverse bound independent of finite real coupling.
Both coercive factors in the original BES resolvent have smallest
Hilbert singular value at least one. The full ordered product,
including the physical dressing, therefore has inverse norm ≤2 in
the exact thermal Hilbert norm. This is useful for finite-g stability,
not a uniform g→∞ asymptotic expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
theorem coercive_norm_lower(T:V→L[ℝ]V)(P:OpCoercive T)(x:V):‖x‖≤‖T x‖:=by
  by_cases E:x=0
  · simp [E]
  have N:0<‖x‖:=norm_pos_iff.mpr E
  have A:= (P x).trans (real_inner_le_norm (T x) x)
  rw [sq] at A
  exact (mul_le_mul_iff_of_pos_right N).mp A
theorem uniform_F_lower(A B:V→L[ℝ]V)(P:OpPositive A)(Q:OpPositive B)(x:V):
    ‖x‖≤2*‖FOp A B x‖:=by
  calc
    _≤‖middle A B Q x‖:=coercive_norm_lower _ (middle_coercive A B P Q) _
    _≤‖doubled B (middle A B Q x)‖:=coercive_norm_lower _ (doubled_coercive B Q) _
    _=‖DEquiv B Q (middle A B Q x)‖:=by rw [D_apply,doubled_eval]
    _=_:=by rw [factor_eval,norm_smul,Real.norm_eq_abs];norm_num
theorem full_resolvent_bound(g:ℝ)(f:H):
    ‖f‖≤2*‖f+(4*g^2)•HOp (fullKernel g) f‖:=by
  rw [←exact_full_operator]
  exact uniform_F_lower _ _ (even_positive g) (odd_positive g) f
theorem physical_quotient_H_bound(g:ℝ):
    ‖BtoH (physicalQuotient g)‖≤2*‖weightedForcing g‖:=by
  have E:=full_resolvent_bound g (BtoH (physicalQuotient g))
  rw [BCF_solution_lifts g (physicalQuotient g) (physicalQuotient_spec g)] at E
  exact E
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.physical_quotient_H_bound

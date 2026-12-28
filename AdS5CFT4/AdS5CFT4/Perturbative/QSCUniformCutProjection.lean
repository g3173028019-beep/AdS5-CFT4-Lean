import AdS5CFT4.Perturbative.QSCBuiltFamilyMixed
import AdS5CFT4.Perturbative.QSCAnalyticParameterBanks

/-! Actual measured cut Q projection is uniformly
controlled by the true finite-transfer matrix error,
with an explicit finite-color (four-row) norm bound.
This upgrades uniform actual mixed-matrix convergence
to the actual sampled Q_i observables. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem downQ_diff_bound(r:Vec4)(Q M:Mat4)(i:Fin 4):
    ‖downQ r Q i-downQ r M i‖≤4*‖r‖*‖Q-M‖:=by
  have J:downQ r Q i-downQ r M i= -(∑a:Fin 4,r a*(Q-M) a i):=by
    simp only [downQ,Pi.neg_apply,vecMul,dotProduct,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [J,norm_neg]
  calc
    _≤∑a:Fin 4,‖r a*(Q-M) a i‖:=norm_sum_le _ _
    _≤∑a:Fin 4,‖r‖*‖Q-M‖:=by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm r a) (Matrix.norm_apply_le_linfty_opNorm (Q-M) a i)
        (norm_nonneg _) (norm_nonneg _)
    _=_:=by simp [Finset.sum_const];ring

theorem uniform_cut_projection {Y:Type*}(K:Set Y)(r:Y→Vec4)(Q:ℕ→Y→Mat4)(M:Y→Mat4)
    (H:TendstoUniformlyOn Q M atTop K)(B:ℝ)(B0:0<B)(Bound:∀q∈K,‖r q‖≤B)(i:Fin 4):
    TendstoUniformlyOn (fun n q=>downQ (r q) (Q n q) i) (fun q=>downQ (r q) (M q) i) atTop K:=by
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε ε0
  have P:0<4*B:=by positivity
  filter_upwards [H (ε/(4*B)) (div_pos ε0 P)] with n N q Q0
  have V:=N q Q0
  rw [dist_eq_norm] at V ⊢
  calc
    _≤4*‖r q‖*‖M q-Q n q‖:=downQ_diff_bound _ _ _ _
    _≤4*B*‖M q-Q n q‖:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Bound q Q0) (by norm_num)) (norm_nonneg _)
    _<ε:=by nlinarith [(lt_div_iff₀ P).mp V]

#print axioms downQ_diff_bound
#print axioms uniform_cut_projection
end AdS5CFT4.Perturbative.QSC.MixedQ

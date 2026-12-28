import AdS5CFT4.Gauge.KasnerCurvature
/-! One independently bounded first-frame-leg curvature block. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 1000000 in
theorem actual_curvature_spatial(q ρ:ℝ)(Ps:Fin 3→ℝ)(i:Fin 3)(b c d:I):
    lowered q ρ Ps (space i) b c d=diagCurv q ρ Ps (space i) b c d:=by
  cases b <;>cases c <;>cases d
  all_goals try (rename_i b c d;cases b <;>cases c <;>cases d)
  all_goals try (rename_i b c;cases b <;>cases c)
  all_goals try (rename_i b;cases b)
  all_goals simp [lowered,curv,omega,brSparse,Pder,diagCurv,sectional,extra,sign,r,τ,space,
    Fintype.sum_option,mul_ite,ite_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_neg,ite_and,eq_comm]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>ring
#print axioms actual_curvature_spatial
end AdS5CFT4.Gauge.Kasner

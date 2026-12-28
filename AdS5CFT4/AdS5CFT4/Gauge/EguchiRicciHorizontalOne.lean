import AdS5CFT4.Gauge.EguchiFrameAlgebra
/-! Independently bounded Ricci row from the actual sparse Koszul. -/
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
open scoped BigOperators
set_option maxHeartbeats 1000000 in
theorem actual_ricci_horizontalone(q dq:Ix→ℝ)(u v du dv:ℝ)(b:Ix):
    ric q dq u v du dv 1 b=if (1:Ix)=b then diagRic q dq u v 1 else 0:=by
  unfold ric curv
  simp_rw [actual_sparse_Γ]
  fin_cases b <;>norm_num [Γfast,br,angularBr,η,diagRic,qsum,Fin.sum_univ_succ] <;>ring
#print axioms actual_ricci_horizontalone
end AdS5CFT4.Gauge.Eguchi

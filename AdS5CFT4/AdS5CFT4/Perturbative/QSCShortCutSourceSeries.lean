import AdS5CFT4.Perturbative.QSCShortCutContourJump
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Actual absolutely summable single-circle QSC source modes. Their
measured boundary function is uniformly convergent on the closed disk,
and holomorphic in the open disk, no assumption of a nonlinear solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Metric
set_option backward.isDefEq.respectTransparency false

def sourceSeries(c:ℕ→ℂ)(w:ℂ):ℂ:=∑' k:ℕ,c k*w^k

theorem source_term_bound(c:ℕ→ℂ)(k:ℕ){w:ℂ}(W:‖w‖≤1):
    ‖c k*w^k‖≤‖c k‖:=by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) W k).trans_eq (one_pow k))

theorem source_series_summable(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖)){w:ℂ}(W:‖w‖≤1):
    Summable (fun k=>‖c k*w^k‖):=
  C.of_norm_bounded (fun k=>by rw [norm_norm];exact source_term_bound c k W)

theorem actual_source_bound(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖)){w:ℂ}(W:‖w‖≤1):
    ‖sourceSeries c w‖≤∑'k,‖c k‖:=by
  have S:=source_series_summable c C W
  unfold sourceSeries
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum (fun k=>source_term_bound c k W) C)

theorem source_series_continuous(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖)):
    ContinuousOn (sourceSeries c) (closedBall (0:ℂ) 1):=by
  unfold sourceSeries
  apply continuousOn_tsum (fun k=>(show Continuous (fun w:ℂ=>c k*w^k) by fun_prop).continuousOn) C
  intro k w W
  exact source_term_bound c k (by simpa [Metric.mem_closedBall,dist_zero_right] using W)

theorem source_series_holomorphic(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖)):
    DifferentiableOn ℂ (sourceSeries c) (ball (0:ℂ) 1):=by
  unfold sourceSeries
  apply Complex.differentiableOn_tsum_of_summable_norm C
    (fun k=>(show Differentiable ℂ (fun w:ℂ=>c k*w^k) by fun_prop).differentiableOn) isOpen_ball
  intro k w W
  have A:‖w‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using W
  exact source_term_bound c k A.le

#print axioms source_series_holomorphic
#print axioms actual_source_bound
end AdS5CFT4.Perturbative.QSC.ShortCut

import AdS5CFT4.Gauge.CompactLinearDysonSolution
noncomputable section
namespace AdS5CFT4.Gauge.CompactLinear
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem dyson_tail_jet{A:ℝ→End E}(H:Continuous A){l r0 u:ℝ}(H0:r0∈Ioo l u)
    (a:E){M:ℝ}(mp:0≤M)(B:∀r∈Icc l u,‖A r‖≤M){r:ℝ}(R:r∈Ioo l u):
    HasDerivAt (fun r=>∑'n:ℕ,dysonStep A r0 a (n+1) r) (∑'n:ℕ,A r (dysonStep A r0 a n r)) r:=by
  let f:ℕ→ℝ→E:=fun n r=>dysonStep A r0 a (n+1) r
  let g:ℕ→ℝ→E:=fun n r=>A r (dysonStep A r0 a n r)
  let b:=dysonDerivativeMajor a M l u
  have BS:Summable b:=dyson_deriv_major_summable a M l u
  have BD:∀n r,r∈Ioo l u→‖g n r‖≤b n:=fun n r R=>
    dyson_deriv_major H ⟨H0.1.le,H0.2.le⟩ a mp B n ⟨R.1.le,R.2.le⟩
  have D:∀n r,r∈Ioo l u→HasDerivAt (f n) (g n r) r:=fun n r _=>dyson_step_d H r0 a n r
  have Z:Summable (fun n:ℕ=>f n r0):=by simp [f,dyson_step_zero]
  have J:HasDerivAt (fun r=>∑'n:ℕ,f n r) (∑'n:ℕ,g n r) r:=
    hasDerivAt_tsum_of_isPreconnected BS isOpen_Ioo (convex_Ioo l u).isPreconnected D BD H0 Z R
  exact J
theorem dyson_actual_solution{A:ℝ→End E}(H:Continuous A){l r0 u:ℝ}(H0:r0∈Ioo l u)
    (a:E){M:ℝ}(mp:0≤M)(B:∀r∈Icc l u,‖A r‖≤M):
    ∀r∈Ioo l u,HasDerivAt (dysonEval A r0 a) (A r (dysonEval A r0 a r)) r:=by
  intro r R
  have D:=dyson_tail_jet H H0 a mp B R
  have S:Summable (fun n:ℕ=>dysonStep A r0 a n r):=dyson_summable H ⟨H0.1.le,H0.2.le⟩ ⟨R.1.le,R.2.le⟩ a mp B
  have V:(∑'n:ℕ,dysonStep A r0 a n r)=dysonEval A r0 a r:=by rw [S.tsum_eq_zero_add];rfl
  have T:(∑'n:ℕ,A r (dysonStep A r0 a n r))=A r (dysonEval A r0 a r):=by rw [←(A r).map_tsum S,V]
  rw [←T]
  exact D.const_add a
#print axioms dyson_actual_solution
end AdS5CFT4.Gauge.CompactLinear

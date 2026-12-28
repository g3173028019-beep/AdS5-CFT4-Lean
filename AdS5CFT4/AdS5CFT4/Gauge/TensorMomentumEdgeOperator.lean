import AdS5CFT4.Gauge.ShearBoundaryModeContinuity
import AdS5CFT4.Gauge.TensorMomentumFixedOperator
import AdS5CFT4.Gauge.TensorMomentumRealMode
/-! Closed-half-plane finite-k scatter operator is the genuine
boundary-continuous optical operator composed with the exact bounded
radial density ratio. No artificial extension at positive real frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler (mulOp)
open scoped Topology
def kEdgeScatter (k:ℝ) (B:Band) (q:ℂ):Hop:=(edgeScatter B q).comp (mulOp (weightMap k B))
theorem kEdge_open {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band):
    kEdgeScatter k B q=tensorScatter k B q:=by unfold kEdgeScatter tensorScatter;rw [edgeScatter_open h]
theorem kWeight_norm (k:ℝ) (B:Band):‖mulOp (weightMap k B)‖≤1+k^2/3:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro U
  change ‖weightMap k B*U‖≤_
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (weightMap_norm k B) (norm_nonneg _))
theorem kEdge_norm {q:ℂ} (h:0≤q.re) (k:ℝ) (B:Band):
    ‖kEdgeScatter k B q‖≤24*width B/‖q‖*(1+k^2/3):=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (edgeScatter_norm h B) (kWeight_norm k B) (ContinuousLinearMap.opNorm_nonneg _) (by positivity [(width_pos B).le]))
theorem kEdge_norm_cont {z:ℂ} (h:0≤z.re) (nz:z≠0) (k:ℝ) (B:Band):
    Tendsto (fun q=>‖kEdgeScatter k B q-kEdgeScatter k B z‖) (𝓝[{q:ℂ|0≤q.re}] z) (𝓝 0):=by
  have V: Tendsto (fun q=>‖edgeScatter B q-edgeScatter B z‖*‖mulOp (weightMap k B)‖)
      (𝓝[{q:ℂ|0≤q.re}] z) (𝓝 0):=by
    simpa only [zero_mul] using (edgeScatter_norm_cont h nz B).mul_const ‖mulOp (weightMap k B)‖
  apply squeeze_zero' _ _ V
  · exact Eventually.of_forall fun _=>ContinuousLinearMap.opNorm_nonneg _
  · filter_upwards with q
    have H:kEdgeScatter k B q-kEdgeScatter k B z=(edgeScatter B q-edgeScatter B z).comp (mulOp (weightMap k B)):=by
      ext U t;rfl
    rw [H];exact ContinuousLinearMap.opNorm_comp_le _ _
theorem kEdge_eval {q:ℂ} (h:0≤q.re) (k:ℝ) (B:Band) (U:S) (t:Seg):
    kEdgeScatter k B q U t=scatterC q B (weightMap k B*U) t:=by
  change edgeScatter B q (weightMap k B*U) t=_
  exact edgeScatter_eval h B _ t
theorem kEdge_real_eval {ω:ℝ} (h:0<ω) (k:ℝ) (B:Band) (U:S) (t:Seg):
    kEdgeScatter k B (-I*(ω:ℂ)) U t=scatter ω B (weightMap k B*U) t:=by
  change edgeScatter B (-I*(ω:ℂ)) (weightMap k B*U) t=_
  exact scatter_boundary_real h B _ t
theorem kEdge_real_bound (k:ℝ) {ω:ℝ} (h:0<ω):
    ‖kEdgeScatter k (narrowRealK k ω h) (-I*(ω:ℂ))‖≤1/2:=by
  have q:0≤(-I*(ω:ℂ)).re:=by simp [Complex.mul_re]
  refine (kEdge_norm q k _).trans ?_
  rw [edge_q_norm h]
  have f:0<1+k^2/3:=by positivity
  have W:=narrow_bound (div_pos h f)
  have A:width (narrowRealK k ω h)*(1+k^2/3)≤ω/100:=by
    have E:=mul_le_mul_of_nonneg_right W f.le
    have v:ω/(1+k^2/3)/100*(1+k^2/3)=ω/100:=by field_simp [f.ne'] <;>ring
    rw [v] at E;exact E
  calc _=24*(width (narrowRealK k ω h)*(1+k^2/3))/ω:=by ring
    _≤1/2:=(div_le_iff₀ h).mpr (by linarith)
#print axioms kEdge_norm_cont
#print axioms kEdge_real_eval
end AdS5CFT4.Gauge.TensorMomentum

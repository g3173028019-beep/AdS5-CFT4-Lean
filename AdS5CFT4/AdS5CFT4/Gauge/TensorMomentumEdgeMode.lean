import AdS5CFT4.Gauge.TensorMomentumEdgeOperator
/-! Weighted finite-k boundary mode has genuine operator-norm
continuous contraction and equals the independently constructed real
oscillatory mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology
def kEdgeMode (k:ℝ) (B:Band) (q:ℂ):S:=Ring.inverse (1-kEdgeScatter k B q) (ContinuousMap.const _ 1)
theorem kEdgeMode_open {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band):kEdgeMode k B q=fixedTensorMode k B q:=by
  unfold kEdgeMode fixedTensorMode;rw [kEdge_open h]
theorem kEdgeMode_fixed (k:ℝ) (B:Band) {q:ℂ} (p:‖kEdgeScatter k B q‖<1):
    kEdgeMode k B q=ContinuousMap.const _ 1+kEdgeScatter k B q (kEdgeMode k B q):=by
  let T:=kEdgeScatter k B q
  have H:((1-T)*Ring.inverse (1-T):Hop)=1:=by rw [NormedRing.inverse_one_sub T p];exact (Units.oneSub T p).mul_inv
  have E:=congrArg (fun Z:Hop=>Z (ContinuousMap.const _ 1)) H
  have A:kEdgeMode k B q-T (kEdgeMode k B q)=ContinuousMap.const _ 1:=E
  exact sub_eq_iff_eq_add.mp A
theorem kEdgeMode_law (k:ℝ) (B:Band) {q:ℂ} (h:0≤q.re) (p:‖kEdgeScatter k B q‖<1) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (kEdgeMode k B q) t=1+scatterC q B (weightMap k B*kEdgeMode k B q) t:=by
  let x:Seg:=⟨t,ht⟩
  have v:=congrArg (fun f:S=>f x) (kEdgeMode_fixed k B p)
  rw [show extn (kEdgeMode k B q) t=kEdgeMode k B q x from ext_val _ x]
  change _=1+scatterC q B (weightMap k B*kEdgeMode k B q) x
  rw [←kEdge_eval h];exact v
theorem kEdgeMode_diff_bound {z q:ℂ} (k:ℝ) (B:Band) (p:‖kEdgeScatter k B z‖<1)
    (w:‖kEdgeScatter k B q‖≤3/4):
    ‖kEdgeMode k B q-kEdgeMode k B z‖≤4*‖kEdgeScatter k B q-kEdgeScatter k B z‖*‖kEdgeMode k B z‖:=by
  have a:=kEdgeMode_fixed k B (w.trans_lt (by norm_num: (3/4:ℝ)<1))
  have b:=kEdgeMode_fixed k B p
  have E:kEdgeMode k B q-kEdgeMode k B z=kEdgeScatter k B q (kEdgeMode k B q-kEdgeMode k B z)+
    (kEdgeScatter k B q-kEdgeScatter k B z) (kEdgeMode k B z):=by
    have A:=congrArg₂ (fun (x y:S)=>x-y) a b
    ext t
    have K:=congrArg (fun f:S=>f t) A
    change kEdgeMode k B q t-kEdgeMode k B z t=
      (kEdgeScatter k B q (kEdgeMode k B q-kEdgeMode k B z)) t+((kEdgeScatter k B q-kEdgeScatter k B z) (kEdgeMode k B z)) t
    rw [map_sub]
    change kEdgeMode k B q t-kEdgeMode k B z t=
      (kEdgeScatter k B q (kEdgeMode k B q) t-kEdgeScatter k B q (kEdgeMode k B z) t)+
      (kEdgeScatter k B q (kEdgeMode k B z) t-kEdgeScatter k B z (kEdgeMode k B z) t)
    change kEdgeMode k B q t-kEdgeMode k B z t=(1+kEdgeScatter k B q (kEdgeMode k B q) t)-(1+kEdgeScatter k B z (kEdgeMode k B z) t) at K
    linear_combination K
  have C:‖kEdgeMode k B q-kEdgeMode k B z‖≤(3/4:ℝ)*‖kEdgeMode k B q-kEdgeMode k B z‖+
        ‖kEdgeScatter k B q-kEdgeScatter k B z‖*‖kEdgeMode k B z‖:=by
    nth_rw 1 [E]
    apply (norm_add_le _ _).trans
    exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right w (norm_nonneg _)))
      (ContinuousLinearMap.le_opNorm _ _)
  linarith
theorem kEdge_near_contraction {z:ℂ} (hz:0≤z.re) (nz:z≠0) (k:ℝ) (B:Band) (p:‖kEdgeScatter k B z‖≤1/2):
    ∀ᶠ q in 𝓝[{q:ℂ|0≤q.re}] z,‖kEdgeScatter k B q‖≤3/4:=by
  filter_upwards [(kEdge_norm_cont hz nz k B).eventually (Iio_mem_nhds (by norm_num: (0:ℝ)<1/4))] with q e
  have A:‖kEdgeScatter k B q‖≤‖kEdgeScatter k B q-kEdgeScatter k B z‖+‖kEdgeScatter k B z‖:=by
    have E:kEdgeScatter k B q-kEdgeScatter k B z+kEdgeScatter k B z=kEdgeScatter k B q:=by
      ext U t;change kEdgeScatter k B q U t-kEdgeScatter k B z U t+kEdgeScatter k B z U t=kEdgeScatter k B q U t;ring
    have N:=ContinuousLinearMap.opNorm_add_le (kEdgeScatter k B q-kEdgeScatter k B z) (kEdgeScatter k B z)
    rw [E] at N;exact N
  linarith
theorem kEdgeMode_cont {z:ℂ} (hz:0≤z.re) (nz:z≠0) (k:ℝ) (B:Band) (p:‖kEdgeScatter k B z‖≤1/2):
    ContinuousWithinAt (kEdgeMode k B) {q:ℂ|0≤q.re} z:=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have D:=((kEdge_norm_cont hz nz k B).const_mul 4).mul_const ‖kEdgeMode k B z‖
  simp only [mul_zero,zero_mul] at D
  apply squeeze_zero' _ _ D
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [kEdge_near_contraction hz nz k B p] with q hq
    exact kEdgeMode_diff_bound k B (p.trans_lt (by norm_num)) hq

theorem kEdgeMode_real (k:ℝ) {ω:ℝ} (h:0<ω):
    kEdgeMode k (narrowRealK k ω h) (-I*(ω:ℂ))=realModeK k ω h:=by
  apply (real_contractingK k h).fixedPoint_unique
  ext t
  have v:=congrArg (fun U:S=>U t) (kEdgeMode_fixed k (narrowRealK k ω h) ((kEdge_real_bound k h).trans_lt (by norm_num)))
  change kEdgeMode k (narrowRealK k ω h) (-I*(ω:ℂ)) t=1+kEdgeScatter k (narrowRealK k ω h) (-I*(ω:ℂ)) (kEdgeMode k (narrowRealK k ω h) (-I*(ω:ℂ))) t at v
  rw [kEdge_real_eval h] at v
  exact v.symm
#print axioms kEdgeMode_cont
#print axioms kEdgeMode_real
end AdS5CFT4.Gauge.TensorMomentum

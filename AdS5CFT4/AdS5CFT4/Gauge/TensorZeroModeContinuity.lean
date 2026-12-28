import AdS5CFT4.Gauge.TensorZeroKernelContinuity
/-! Genuine q→0 fixed-band horizon state. A uniform contraction remains
valid near zero, and the true zero log-kernel is the norm-limit of
the original damped/oscillatory operators. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler (mulOp)
open scoped Topology
def zeroAwareScatter (k:ℝ) (B:Band) (q:ℂ):Hop:=
  if q=0 then zeroTensorOp k B else kEdgeScatter k B q
theorem aware_zero (k:ℝ) (B:Band):zeroAwareScatter k B 0=zeroTensorOp k B:=by simp [zeroAwareScatter]
theorem aware_nonzero (k:ℝ) (B:Band) {q:ℂ} (h:q≠0):zeroAwareScatter k B q=kEdgeScatter k B q:=by simp [zeroAwareScatter,h]
theorem aware_change (k:ℝ) (B:Band) {q:ℂ} (h:0≤q.re):
    ‖zeroAwareScatter k B q-zeroTensorOp k B‖≤24*width B*(1+k^2/3)*zeroErrIntegral q:=by
  by_cases e:q=0
  · subst q;rw [aware_zero]
    have Z:zeroTensorOp k B-zeroTensorOp k B=0:=by ext U t;simp
    rw [Z,ContinuousLinearMap.opNorm_zero];positivity [zeroErrIntegral_nonneg 0,(width_pos B).le]
  rw [aware_nonzero k B e]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [zeroErrIntegral_nonneg q,(width_pos B).le])
  intro U
  apply (ContinuousMap.norm_le _ (by positivity [zeroErrIntegral_nonneg q,(width_pos B).le])).mpr
  intro t
  have A:=scatter_zero_change h e B (weightMap k B*U) t.property
  change ‖kEdgeScatter k B q U t-zeroTail B (weightMap k B*U) t‖≤_
  rw [kEdge_eval h]
  refine A.trans ?_
  unfold cap
  have N:‖weightMap k B*U‖≤(1+k^2/3)*‖U‖:=(norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (weightMap_norm k B) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left N (by positivity [(width_pos B).le])) (zeroErrIntegral_nonneg q)).trans_eq (by ring)
theorem aware_norm_cont (k:ℝ) (B:Band):
    Tendsto (fun q=>‖zeroAwareScatter k B q-zeroTensorOp k B‖) (𝓝[edgeSet] 0) (𝓝 0):=by
  have T:=((zeroErrIntegral_limit.mono_left (nhdsWithin_le_nhds (s:=edgeSet))).const_mul (24*width B*(1+k^2/3)))
  simp only [mul_zero] at T
  apply squeeze_zero' _ _ T
  · exact Eventually.of_forall fun _=>ContinuousLinearMap.opNorm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with q h;exact aware_change k B h
def resolveMode (T:Hop):S:=Ring.inverse (1-T) (ContinuousMap.const _ 1)
theorem resolve_fixed {T:Hop} (p:‖T‖<1):resolveMode T=ContinuousMap.const _ 1+T (resolveMode T):=by
  have H:((1-T)*Ring.inverse (1-T):Hop)=1:=by rw [NormedRing.inverse_one_sub T p];exact (Units.oneSub T p).mul_inv
  have E:=congrArg (fun Z:Hop=>Z (ContinuousMap.const _ 1)) H
  have A:resolveMode T-T (resolveMode T)=ContinuousMap.const _ 1:=E
  exact sub_eq_iff_eq_add.mp A
theorem resolve_diff {T U:Hop} (p:‖U‖<1) (w:‖T‖≤3/4):
    ‖resolveMode T-resolveMode U‖≤4*‖T-U‖*‖resolveMode U‖:=by
  have a:=resolve_fixed (T:=T) (w.trans_lt (by norm_num: (3/4:ℝ)<1))
  have b:=resolve_fixed p
  have E:resolveMode T-resolveMode U=T (resolveMode T-resolveMode U)+(T-U) (resolveMode U):=by
    rw [map_sub]
    have Z:resolveMode T-resolveMode U=T (resolveMode T)-U (resolveMode U):=by
      calc _=(ContinuousMap.const _ 1+T (resolveMode T))-(ContinuousMap.const _ 1+U (resolveMode U)):=congrArg₂ (fun (x y:S)=>x-y) a b
        _=_:=by abel
    rw [Z]
    change T (resolveMode T)-U (resolveMode U)=T (resolveMode T)-T (resolveMode U)+(T (resolveMode U)-U (resolveMode U))
    abel
  have C:‖resolveMode T-resolveMode U‖≤(3/4:ℝ)*‖resolveMode T-resolveMode U‖+‖T-U‖*‖resolveMode U‖:=by
    nth_rw 1 [E]
    exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right w (norm_nonneg _))) (ContinuousLinearMap.le_opNorm _ _))
  linarith
def zeroAwareMode (k:ℝ) (B:Band) (q:ℂ):S:=resolveMode (zeroAwareScatter k B q)
theorem aware_near (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖≤1/2):
    ∀ᶠ q in 𝓝[edgeSet] (0:ℂ),‖zeroAwareScatter k B q‖≤3/4:=by
  filter_upwards [(aware_norm_cont k B).eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1/4))] with q h
  have A:‖zeroAwareScatter k B q‖≤‖zeroAwareScatter k B q-zeroTensorOp k B‖+‖zeroTensorOp k B‖:=by
    have E:zeroAwareScatter k B q-zeroTensorOp k B+zeroTensorOp k B=zeroAwareScatter k B q:=by abel
    have N:=ContinuousLinearMap.opNorm_add_le (zeroAwareScatter k B q-zeroTensorOp k B) (zeroTensorOp k B)
    rw [E] at N;exact N
  linarith
theorem aware_mode_cont (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖≤1/2):
    ContinuousWithinAt (zeroAwareMode k B) edgeSet 0:=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have T:=((aware_norm_cont k B).const_mul 4).mul_const ‖resolveMode (zeroTensorOp k B)‖
  simp only [mul_zero,zero_mul] at T
  apply squeeze_zero' _ _ T
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [aware_near k B p] with q h
    unfold zeroAwareMode;rw [aware_zero]
    exact resolve_diff (p.trans_lt (by norm_num)) h
theorem zero_mode_law (k:ℝ) (B:Band) (p:‖zeroTensorOp k B‖<1) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (zeroAwareMode k B 0) t=1+zeroTail B (weightMap k B*zeroAwareMode k B 0) t:=by
  let x:Seg:=⟨t,ht⟩
  have A:=congrArg (fun U:S=>U x) (resolve_fixed p)
  unfold zeroAwareMode;rw [aware_zero]
  rw [show extn (resolveMode (zeroTensorOp k B)) t=resolveMode (zeroTensorOp k B) x from ext_val _ x]
  exact A
theorem aware_mode_open {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band):
    zeroAwareMode k B q=fixedTensorMode k B q:=by
  unfold zeroAwareMode resolveMode fixedTensorMode;rw [aware_nonzero k B (q_ne h),kEdge_open h]
#print axioms aware_norm_cont
#print axioms aware_mode_cont
#print axioms zero_mode_law
end AdS5CFT4.Gauge.TensorMomentum.Static

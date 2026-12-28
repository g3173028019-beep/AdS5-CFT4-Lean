import AdS5CFT4.Gauge.ShearBoundaryScatterOperator
/-! Actual horizon mode extends continuously from the damped complex
region to every strictly positive real Lorentzian frequency. Use the
fixed narrow band from that real frequency. The norm estimate of the
actual fixed-point difference proves continuity without any assumed
analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology
def edgeMode (B:Band) (q:ℂ):S:=Ring.inverse (1-edgeScatter B q) (ContinuousMap.const _ 1)
theorem edgeMode_open {q:ℂ} (h:0<q.re) (B:Band):edgeMode B q=localMode B q:=by
  unfold edgeMode localMode;rw [edgeScatter_open h]
theorem edgeMode_fixed (B:Band) {q:ℂ} (p:‖edgeScatter B q‖<1):
    edgeMode B q=ContinuousMap.const _ 1+edgeScatter B q (edgeMode B q):=by
  let T:=edgeScatter B q
  have H:((1-T)*Ring.inverse (1-T):Hop)=1:=by rw [NormedRing.inverse_one_sub T p];exact (Units.oneSub T p).mul_inv
  have E:=congrArg (fun Z:Hop=>Z (ContinuousMap.const _ 1)) H
  have A:edgeMode B q-T (edgeMode B q)=ContinuousMap.const _ 1:=E
  exact sub_eq_iff_eq_add.mp A
theorem edgeMode_law (B:Band) {q:ℂ} (h:0≤q.re) (p:‖edgeScatter B q‖<1) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (edgeMode B q) t=1+scatterC q B (edgeMode B q) t:=by
  let x:Seg:=⟨t,ht⟩
  have v:=congrArg (fun f:S=>f x) (edgeMode_fixed B p)
  rw [show extn (edgeMode B q) t=edgeMode B q x from ext_val _ x]
  change _=1+scatterC q B (edgeMode B q) x
  rw [←edgeScatter_eval h];exact v
theorem edgeMode_diff_bound {z q:ℂ} (B:Band) (p:‖edgeScatter B z‖<1)
    (w:‖edgeScatter B q‖≤3/4):
    ‖edgeMode B q-edgeMode B z‖≤4*‖edgeScatter B q-edgeScatter B z‖*‖edgeMode B z‖:=by
  have a:=edgeMode_fixed B (w.trans_lt (by norm_num: (3/4:ℝ)<1))
  have b:=edgeMode_fixed B p
  have E:edgeMode B q-edgeMode B z=edgeScatter B q (edgeMode B q-edgeMode B z)+
    (edgeScatter B q-edgeScatter B z) (edgeMode B z):=by
    have A:=congrArg₂ (fun (x y:S)=>x-y) a b
    ext t
    have K:=congrArg (fun f:S=>f t) A
    change edgeMode B q t-edgeMode B z t=
      (edgeScatter B q (edgeMode B q-edgeMode B z)) t+((edgeScatter B q-edgeScatter B z) (edgeMode B z)) t
    rw [map_sub]
    change edgeMode B q t-edgeMode B z t=
      (edgeScatter B q (edgeMode B q) t-edgeScatter B q (edgeMode B z) t)+
      (edgeScatter B q (edgeMode B z) t-edgeScatter B z (edgeMode B z) t)
    change edgeMode B q t-edgeMode B z t=(1+edgeScatter B q (edgeMode B q) t)-(1+edgeScatter B z (edgeMode B z) t) at K
    linear_combination K
  have C:‖edgeMode B q-edgeMode B z‖≤(3/4:ℝ)*‖edgeMode B q-edgeMode B z‖+
        ‖edgeScatter B q-edgeScatter B z‖*‖edgeMode B z‖:=by
    nth_rw 1 [E]
    apply (norm_add_le _ _).trans
    exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right w (norm_nonneg _)))
      (ContinuousLinearMap.le_opNorm _ _)
  linarith
theorem edge_near_contraction {z:ℂ} (hz:0≤z.re) (nz:z≠0) (B:Band) (p:‖edgeScatter B z‖≤1/2):
    ∀ᶠ q in 𝓝[{q:ℂ|0≤q.re}] z,‖edgeScatter B q‖≤3/4:=by
  filter_upwards [(edgeScatter_norm_cont hz nz B).eventually (Iio_mem_nhds (by norm_num: (0:ℝ)<1/4))] with q e
  have A:‖edgeScatter B q‖≤‖edgeScatter B q-edgeScatter B z‖+‖edgeScatter B z‖:=by
    have E:edgeScatter B q-edgeScatter B z+edgeScatter B z=edgeScatter B q:=by
      ext U t;change edgeScatter B q U t-edgeScatter B z U t+edgeScatter B z U t=edgeScatter B q U t;ring
    have N:=ContinuousLinearMap.opNorm_add_le (edgeScatter B q-edgeScatter B z) (edgeScatter B z)
    rw [E] at N;exact N
  linarith
theorem edgeMode_cont {z:ℂ} (hz:0≤z.re) (nz:z≠0) (B:Band) (p:‖edgeScatter B z‖≤1/2):
    ContinuousWithinAt (edgeMode B) {q:ℂ|0≤q.re} z:=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have D:=((edgeScatter_norm_cont hz nz B).const_mul 4).mul_const ‖edgeMode B z‖
  simp only [mul_zero,zero_mul] at D
  apply squeeze_zero' _ _ D
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [edge_near_contraction hz nz B p] with q hq
    exact edgeMode_diff_bound B (p.trans_lt (by norm_num)) hq
theorem edge_q_norm {ω:ℝ} (h:0<ω):‖-I*(ω:ℂ)‖=ω:=by rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
theorem edge_real_bound {ω:ℝ} (h:0<ω):‖edgeScatter (narrow ω h) (-I*(ω:ℂ))‖≤1/2:=by
  have p:0≤(-I*(ω:ℂ)).re:=by simp [Complex.mul_re]
  refine (edgeScatter_norm p _).trans ?_
  rw [edge_q_norm h]
  exact (div_le_iff₀ h).mpr (by linarith [narrow_bound h])
theorem edgeMode_real {ω:ℝ} (h:0<ω):edgeMode (narrow ω h) (-I*(ω:ℂ))=ingoing ω h:=by
  apply ingoing_unique h
  intro t
  have p:0≤(-I*(ω:ℂ)).re:=by simp [Complex.mul_re]
  have v:=congrArg (fun U:S=>U t) (edgeMode_fixed (narrow ω h) ((edge_real_bound h).trans_lt (by norm_num)))
  change edgeMode (narrow ω h) (-I*(ω:ℂ)) t=1+edgeScatter (narrow ω h) (-I*(ω:ℂ)) (edgeMode (narrow ω h) (-I*(ω:ℂ))) t at v
  rw [scatter_boundary_real h] at v;exact v
#print axioms edgeMode_cont
#print axioms edgeMode_real
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped


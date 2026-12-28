import AdS5CFT4.Gauge.VaidyaKGEquation
/-! Thin incoming-shell limit from genuine smooth layer solutions of
the original EF equation. Integrating only over the original advanced
time gives the exact endpoint jump of 2w Φ_r+w'Φ plus the true
spatial row integral. Uniformly bounded spatial rows make this
integral vanish as the layer shrinks; trace continuity is not
assumed in deriving the jump condition. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Filter Set MeasureTheory
open scoped Topology Interval
structure Layer (L k M2 r ε:ℝ) where
  m : ℝ→ℝ
  φ : ℝ→ℝ→ℝ
  a : ℝ→ℝ→ℝ
  b : ℝ→ℝ→ℝ
  c : ℝ→ℝ
  d : ℝ→ℝ
  φ_cont : ContinuousOn (fun t=>φ t r) (Icc (-ε) ε)
  b_cont : ContinuousOn (fun t=>b t r) (Icc (-ε) ε)
  φ_v : ∀t∈Ioo (-ε) ε,HasDerivAt (fun v=>φ v r) (a t r) t
  φ_r : ∀t∈Ioo (-ε) ε,HasDerivAt (φ t) (b t r) r
  b_v : ∀t∈Ioo (-ε) ε,HasDerivAt (fun v=>b v r) (c t) t
  a_r : ∀t∈Ioo (-ε) ε,HasDerivAt (a t) (c t) r
  b_r : ∀t∈Ioo (-ε) ε,HasDerivAt (b t) (d t) r
  on_shell : ∀t∈Ioo (-ε) ε,rawEL L k M2 m φ a b t r=0
namespace Layer
variable {L k M2 r ε:ℝ}
def row (S:Layer L k M2 r ε)(t:ℝ):ℝ:=
  spatialRow L (S.m t) r k M2 (S.φ t r) (S.b t r) (S.d t)
def timeMomentum (S:Layer L k M2 r ε)(t:ℝ):ℝ:=
  2*weight L r*S.b t r+weightD L r*S.φ t r
theorem momentum_jet (S:Layer L k M2 r ε)(rp:0<r){t:ℝ}(ht:t∈Ioo (-ε) ε):
    HasDerivAt S.timeMomentum (-S.row t) t:=by
  have P:waveRow L (S.m t) r k M2 (S.φ t r) (S.a t r) (S.b t r) (S.c t) (S.d t)=0:=
    (physical_wave rp S.m S.φ S.a S.b (S.b_v t ht) (S.a_r t ht) (S.b_r t ht)).mp (S.on_shell t ht)
  unfold waveRow at P
  apply (true_time_flux (L:=L) (r:=r) (S.φ_v t ht) (S.b_v t ht)).congr_deriv
  unfold row
  linarith
theorem exact_layer_work (S:Layer L k M2 r ε)(rp:0<r)(ep:0<ε)
    (I:IntervalIntegrable S.row volume (-ε) ε):
    S.timeMomentum ε-S.timeMomentum (-ε)= -(∫v in -ε..ε,S.row v):=by
  have C:ContinuousOn S.timeMomentum (Icc (-ε) ε):=
    (S.b_cont.const_mul (2*weight L r)).add (S.φ_cont.const_mul (weightD L r))
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) C
    (fun v hv=>S.momentum_jet rp hv) I.neg
  rw [intervalIntegral.integral_neg] at E
  exact E.symm
theorem actual_layer_bound (S:Layer L k M2 r ε)(rp:0<r)(ep:0<ε){M:ℝ}
    (I:IntervalIntegrable S.row volume (-ε) ε)
    (B:∀v∈Icc (-ε) ε,‖S.row v‖≤M):
    ‖S.timeMomentum ε-S.timeMomentum (-ε)‖≤2*ε*M:=by
  rw [S.exact_layer_work rp ep I,norm_neg]
  have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:= -ε) (b:=ε) (f:=S.row)
    (fun v hv=>by
      have order: -ε≤ε:=by linarith
      rw [uIoc_of_le order] at hv
      exact B v ⟨hv.1.le,hv.2⟩)
  have X:|ε-(-ε)|=2*ε:=by rw [abs_of_nonneg (by linarith)];ring
  rw [X] at A
  simpa [mul_comm] using A
end Layer
theorem genuine_shell_jump {L k M2 r M phiP phiM bP bM:ℝ}(rp:0<r)(MN:0≤M)
    {ε:ℕ→ℝ}(ep:∀n,0<ε n)(lim:Tendsto ε atTop (𝓝 0))
    (S:(n:ℕ)→Layer L k M2 r (ε n))
    (I:∀n,IntervalIntegrable (S n).row volume (-(ε n)) (ε n))
    (B:∀n,∀v∈Icc (-(ε n)) (ε n),‖(S n).row v‖≤M)
    (AP:Tendsto (fun n=>(S n).φ (ε n) r) atTop (𝓝 phiP))
    (AM:Tendsto (fun n=>(S n).φ (-(ε n)) r) atTop (𝓝 phiM))
    (BP:Tendsto (fun n=>(S n).b (ε n) r) atTop (𝓝 bP))
    (BM:Tendsto (fun n=>(S n).b (-(ε n)) r) atTop (𝓝 bM)):
    2*weight L r*(bP-bM)+weightD L r*(phiP-phiM)=0:=by
  let J:=fun n=>(S n).timeMomentum (ε n)-(S n).timeMomentum (-(ε n))
  have Q:∀n,‖J n‖≤2*(ε n)*M:=fun n=>(S n).actual_layer_bound rp (ep n) (I n) (B n)
  have E:Tendsto (fun n=>2*(ε n)*M) atTop (𝓝 0):=by simpa using (lim.const_mul 2).mul_const M
  have E':Tendsto (fun n=>‖J n‖) atTop (𝓝 0):=squeeze_zero (fun n=>norm_nonneg _) Q E
  have Z:Tendsto J atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr E'
  have P:=((BP.const_mul (2*weight L r)).add (AP.const_mul (weightD L r))).sub
    ((BM.const_mul (2*weight L r)).add (AM.const_mul (weightD L r)))
  have P':Tendsto J atTop (𝓝 (2*weight L r*(bP-bM)+weightD L r*(phiP-phiM))):=by
    have K:(2*weight L r*bP+weightD L r*phiP)-(2*weight L r*bM+weightD L r*phiM)=
      2*weight L r*(bP-bM)+weightD L r*(phiP-phiM):=by ring
    rw [K] at P
    exact P
  exact tendsto_nhds_unique P' Z
#print axioms Layer.exact_layer_work
#print axioms genuine_shell_jump
end AdS5CFT4.Gauge.VaidyaKG

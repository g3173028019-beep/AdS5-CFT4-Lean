import AdS5CFT4.Gauge.BulkSoundMetricEinstein
import AdS5CFT4.Gauge.BulkSoundMetricMode
import AdS5CFT4.Gauge.BulkSoundBranch

/-! # Actual normalizable gravitational sound modes in all four metric components
Every small nonzero acoustic momentum admits the full vacuum Einstein
metric on any compact interval from the boundary up to, but excluding,
the horizon in the singular Schwarzschild/radial gauge. The master itself
has the infalling endpoint already on the whole exterior. We distinguish
these facts from regularity of every individual gauge potential at u=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Filter Set Ix
open scoped Topology

def EinsteinLift (w q:ℂ) (R:ℝ) (Q:ℝ→ℂ) (v:V4) :Prop := ∃ H D:ℝ→V4,Continuous H ∧ H 0=v ∧
  (∀r∈Icc (0:ℝ) R,Z w q r (pack (H r))=Q r) ∧
  ∀r∈Ioo (0:ℝ) R, HasDerivAt H (D r) r ∧ ∃ e:V4,HasDerivAt D e r ∧
    let s:=pack (H r);let d:=pack (D r);let a:=pack e
    ein w q r s d a t t=0 ∧ ein w q r s d a t z=0 ∧ ein w q r s d a z z=0 ∧
    ein w q r s d a x x=0 ∧ Euu w q r s d a=0 ∧ Ec w q r s d=0 ∧ E0r w q r s d=0 ∧ E1r w q r s d=0

private theorem proper {R:ℝ} (h1:R<1) {r:ℝ} (hr:r∈Icc (0:ℝ) R) : 0<1-r^2 := by
  have hi:=hr.2.trans_lt h1;nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+r by linarith [hr.1])]
theorem interval_regular {q c:ℂ} {R:ℝ} (h1:R<1) (nq:q≠0) (ok:good c q) :
    (∀r:Icc 0 R,f (r:ℝ)≠0) ∧ (∀r:Icc 0 R,q^2*(((r:ℝ):ℂ)^2-3)+3*(c*q)^2≠0) := by
  constructor
  · intro r;unfold f;exact_mod_cast (proper h1 r.property).ne'
  · intro r;rw [show q^2*(((r:ℝ):ℂ)^2-3)+3*(c*q)^2=q^2*g c (r:ℝ) by unfold g;ring]
    exact mul_ne_zero (pow_ne_zero _ nq) (g_nz ok.1 ⟨r,r.property.1,r.property.2.trans h1.le⟩)

set_option maxHeartbeats 430000 in
theorem soundMetric {c q:ℂ} {R:ℝ} (r0:0≤R) (r1:R<1) (nq:q≠0) (ok:good c q) (ev:evans c q=0) :
    EinsteinLift (c*q) q R (metricMode c q) 0 := by
  obtain ⟨F,N⟩:=interval_regular r1 nq ok
  have Cy:Continuous (normalY c q):=continuous_iff_continuousAt.mpr (fun x=>(y_der c q x).continuousAt)
  have Ci:ContinuousOn (ing (c*q)) (Icc (0:ℝ) R):=by unfold ing;fun_prop (disch:=intros;apply (proper r1 ‹_›).ne')
  have Cl:ContinuousOn (fun u:ℝ=>ingLog (c*q) u) (Icc 0 R):=by
    unfold ingLog;exact ((continuous_const.mul continuous_ofReal).continuousOn.div (continuous_const.sub (continuous_ofReal.pow 2)).continuousOn (fun t h=>F ⟨t,h⟩))
  have C0:Continuous (regMode c q):=(continuous_ofReal.pow 2).mul Cy
  have C1:Continuous (regModeD c q):=((continuous_const.mul continuous_ofReal).mul Cy).add ((continuous_ofReal.pow 2).mul (ext_cont _))
  apply true_metric_chart (T:=metricModeD c q) (U:=deriv (metricModeD c q)) r0 (c*q) q 0
  · simp [Z,soundZ,pack,(physical_endpoints c q).1]
  · exact Ci.mul C0.continuousOn
  · exact Ci.mul (C1.continuousOn.add (Cl.mul C0.continuousOn))
  · intro t ht;have v:t∈Ioo (0:ℝ) 1:=⟨ht.1,ht.2.trans r1⟩
    obtain ⟨d,hd,_⟩:=on_shell ok ev v
    have U: DifferentiableAt ℝ (fun x:ℝ=>(x:ℂ)) t:=(hasDerivAt_id' t).ofReal_comp.differentiableAt
    have rr:DifferentiableAt ℝ (regModeD c q) t:=(((differentiableAt_const (2:ℂ)).mul U).mul (y_der c q t).differentiableAt).add ((U.pow 2).mul hd.differentiableAt)
    have m:DifferentiableAt ℝ (metricModeD c q) t:=by
      unfold metricModeD;exact (ing_deriv v _).differentiableAt.mul (rr.add ((ingLog_deriv v _).differentiableAt.mul (reg_diff c q t).differentiableAt))
    have loc:deriv (metricMode c q)=ᶠ[𝓝 t] metricModeD c q:=by
      filter_upwards [Ioo_mem_nhds v.1 v.2] with u e;exact (original_d c q e).deriv
    refine ⟨original_d c q v,m.hasDerivAt,?_⟩
    simpa only [(original_d c q v).deriv,loc.deriv_eq] using original_equation ok ev v
  · exact F
  · exact N

/-- Both poles lift to original full metric fields on every such chart. -/
theorem branches_lift {b:ℂ} (hb:b^2=1/3) :
    ∃ c:ℂ→ℂ,c 0=b ∧ HasDerivAt c (-I/3) 0 ∧ ∀ᶠ q in 𝓝[≠] (0:ℂ),
      (∀R:ℝ,0≤R→R<1→EinsteinLift (c q*q) q R (metricMode (c q) q) 0) ∧
      Tendsto (fun u:ℝ=>metricMode (c q) q u/(u:ℂ)^2) (𝓝[>] 0) (𝓝 (profile (c q) q VectorShear.zero)) ∧
      profile (c q) q VectorShear.zero≠0 := by
  obtain ⟨c,cb,cd,root,_⟩:=sound_branch hb
  refine ⟨c,cb,cd,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds root] with q nq h
  refine ⟨fun R r0 r1=>soundMetric r0 r1 nq h.1 h.2.1,(physical_endpoints _ _).2.2,?_⟩
  exact h.2.2
#print axioms branches_lift
end AdS5CFT4.Gauge.BulkSound.Raw

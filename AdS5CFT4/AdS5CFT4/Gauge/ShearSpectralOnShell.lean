import AdS5CFT4.Gauge.ShearSpectralVariational
/-! # Original Euclidean stationary radial trajectories and the thermal UV flux
A(q,v) is the true action difference with the vacuum boundary cross term
removed. For a regular homogeneous Einstein tensor solution U+v, its
stationarity and vanishing relative endpoint work give A(q,v)≤A(q,0),
without assuming the high-frequency coefficient or that it minimizes.
Existence/real-time identification of a regular family is distinct. The independent geometric action and physical units are in ShearSpectralAction; this pure variational lemma does not import them. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Filter Set MeasureTheory
open scoped Topology
def thermalFlux (q:ℝ) (v:ℝ→ℝ) (x:ℝ):=wt q x*(V x+deriv v x)
def vacuumFlux (x:ℝ):=w0 x*V x
def excess (q:ℝ) (v:ℝ→ℝ) (x:ℝ):=q^4*wt q x*((v x)^2+(deriv v x)^2)
def C (q:ℝ) (v:ℝ→ℝ) (x:ℝ):=if x≤0 then 0 else 2*q^4*(thermalFlux q v x-vacuumFlux x)*v x
def B (q x:ℝ):=Z q x*energy x
theorem vacuumFlux_d {x:ℝ} (h:0<x):HasDerivAt vacuumFlux (w0 x*U x) x:=by
  have w:=(hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_pow 3 x) (pow_ne_zero 3 h.ne')
  have e:HasDerivAt w0 (-(3*x^2)/(x^3)^2) x:=by apply w.congr_deriv;norm_num
  apply (e.mul (vacuum_wave h).2).congr_deriv;unfold w0;field_simp [h.ne'];ring
theorem measured_action {x:ℝ} (hx:0<x) (q:ℝ) (v:ℝ→ℝ) (D:DifferentiableAt ℝ v x):
    q^4*(wt q x*((U x+v x)^2+(V x+deriv v x)^2)-w0 x*energy x) =
      action q v x+deriv (fun t=>2*q^4*vacuumFlux t*v t) x:=by
  have K:HasDerivAt (fun t=>2*q^4*vacuumFlux t*v t) _ x:=((vacuumFlux_d hx).const_mul (2*q^4)).mul D.hasDerivAt
  rw [K.deriv]
  unfold action energy Z vacuumFlux;ring
structure Regular (q:ℝ) (v:ℝ→ℝ):Prop where
  trial : admissible q v
  equation : ∀x∈Ioi (0:ℝ),HasDerivAt (thermalFlux q v) (wt q x*(U x+v x)) x
  finite : IntegrableOn (excess q v) (Ioi 0)
  uvWork : Tendsto (C q v) (𝓝[>] 0) (𝓝 0)
  irWork : Tendsto (C q v) atTop (𝓝 0)
theorem C_d {q:ℝ} {v:ℝ→ℝ} (R:Regular q v) {x:ℝ} (h:0<x):
    HasDerivAt (C q v) (action q v x-B q x+excess q v x) x:=by
  have D:HasDerivAt v (deriv v x) x:=(R.trial.1 x h).differentiableAt (Ioi_mem_nhds h) |>.hasDerivAt
  have a:=(((R.equation x h).sub (vacuumFlux_d h)).const_mul (2*q^4)).mul D
  apply (a.congr_deriv (show _=action q v x-B q x+excess q v x by unfold action B energy Z excess thermalFlux vacuumFlux;simp only [Pi.sub_apply];ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with t ht;change 0<t at ht;simp [C,not_le.mpr ht]
theorem on_shell_le_trial {q:ℝ} (p:0<q) {v:ℝ→ℝ} (R:Regular q v):
    (∫ x in Ioi (0:ℝ),action q v x)≤∫x in Ioi (0:ℝ),B q x:=by
  have i:IntegrableOn (B q) (Ioi 0):=dom_upper p
  have iA:=R.trial.2.2
  have iD:IntegrableOn (fun x=>action q v x-B q x+excess q v x) (Ioi 0):=(iA.sub i).add R.finite
  have uv:ContinuousWithinAt (C q v) (Ici 0) 0:=by
    have e : Ici (0:ℝ)=insert 0 (Ioi 0):=by ext x;simp only [mem_Ici,mem_insert_iff,mem_Ioi];exact ⟨fun h=>h.eq_or_lt.imp Eq.symm id,fun h=>h.elim (fun e=>e.ge) le_of_lt⟩
    rw [e,continuousWithinAt_insert_self];change Tendsto _ _ (𝓝 (C q v 0));simpa [C] using R.uvWork
  have int:=integral_Ioi_of_hasDerivAt_of_tendsto uv (fun x h=>C_d R h) iD R.irWork
  have sub:IntegrableOn (fun x=>action q v x-B q x) (Ioi 0):=iA.sub i
  rw [integral_add sub R.finite,integral_sub iA i] at int
  have pE:0≤∫x in Ioi (0:ℝ),excess q v x:=by
    apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have t:=((scaled_inverse p hx).1).1;unfold excess wt;positivity
  simp [C] at int;linarith
theorem actual_mode_high_frequency {v:ℝ→ℝ→ℝ} (modes:∀ᶠ q in atTop,Regular q (v q)):
    Tendsto (fun q=>∫x in Ioi (0:ℝ),action q (v q) x) atTop (𝓝 (6/5)):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' true_high_frequency upper_limit
  · filter_upwards [eventually_gt_atTop (0:ℝ),modes] with q qp R
    have minor (a:ℝ) (i:a∈values q):(∫x in Ioi (0:ℝ),lowerW q x*energy x)≤a:=by
      obtain ⟨v,t,rfl⟩:=i;apply integral_mono_ae (dom_lower qp) t.2.2
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact bound_point qp hx _
    exact csInf_le ⟨_,minor⟩ ⟨v q,R.trial,rfl⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ),modes] with _ h r;exact on_shell_le_trial h r
#print axioms measured_action
#print axioms actual_mode_high_frequency
end AdS5CFT4.Gauge.ShearSpectral

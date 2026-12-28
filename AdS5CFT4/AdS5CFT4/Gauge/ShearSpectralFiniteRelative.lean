import AdS5CFT4.Gauge.ShearSpectralFluxLimit
/-! Finite relative action from actual endpoint work, not an assumed
global integrability estimate. The exact relative radial work derivative
equals (positive action + positive excess) − the integrable vacuum trial.
Integrating the vacuum trial primitive therefore proves both finite
energies with no expansion beyond the leading source term. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Filter Set MeasureTheory
open scoped Topology
theorem B_cont {q:ℝ} (h:0<q):ContinuousOn (B q) (Ioi (0:ℝ)):=(contWeights h).1.mul contE
theorem B_primitive_d {q x:ℝ} (h:0<q) (p:0<x):
    HasDerivAt (fun y=>∫t in (0:ℝ)..y,B q t) (B q x) x:=by
  have i:IntervalIntegrable (B q) volume 0 x:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mpr ((dom_upper h).mono_set Ioc_subset_Ioi_self)
  have c:ContinuousAt (B q) x:=((B_cont h) x p).continuousAt (Ioi_mem_nhds p)
  have m:StronglyMeasurableAtFilter (B q) (𝓝 x) volume:=ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun t ht=>((B_cont h) t ht).continuousAt (Ioi_mem_nhds ht)) x p
  exact intervalIntegral.integral_hasDerivAt_right i m c
theorem B_primitive_uv {q:ℝ} (h:0<q):Tendsto (fun x=>∫t in (0:ℝ)..x,B q t) (𝓝[>] 0) (𝓝 0):=by
  have L:Tendsto (fun x=>∫t in Ioi x,B q t) (𝓝[>] (0:ℝ)) (𝓝 (∫t in Ioi (0:ℝ),B q t)):=tail_cont (dom_upper h)
  have a:=L.const_sub (∫t in Ioi (0:ℝ),B q t)
  simp only [sub_self] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with x (p:0<x)
  exact intervalIntegral.integral_Ioi_sub_Ioi (dom_upper h) p.le
theorem work_d_direct {q:ℝ} {v:ℝ→ℝ}
    (D:DifferentiableOn ℝ v (Ioi 0))
    (eq:∀x∈Ioi (0:ℝ),HasDerivAt (thermalFlux q v) (wt q x*(U x+v x)) x)
    {x:ℝ} (p:0<x):
    HasDerivAt (C q v) (action q v x-B q x+excess q v x) x:=by
  have d:HasDerivAt v (deriv v x) x:=(D x p).differentiableAt (Ioi_mem_nhds p) |>.hasDerivAt
  have a:=(((eq x p).sub (vacuumFlux_d p)).const_mul (2*q^4)).mul d
  apply (a.congr_deriv (show _=action q v x-B q x+excess q v x by unfold action B energy Z excess thermalFlux vacuumFlux;simp only [Pi.sub_apply];ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds p] with t ht;change 0<t at ht;simp [C,not_le.mpr ht]
theorem relative_nonneg {q:ℝ} (h:0<q) {x:ℝ} (p:0<x) (v:ℝ→ℝ):
    0≤action q v x ∧ 0≤excess q v x:=by
  have W:=weights h p
  have t:0<y q x:=(scaled_inverse h p).1.1
  constructor
  · unfold action
    exact add_nonneg (by unfold w0;positivity) (mul_nonneg (W.1.trans W.2.1) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  · unfold excess wt;positivity
theorem relative_cont {q:ℝ} {v:ℝ→ℝ} (h:0<q)
    (D:DifferentiableOn ℝ v (Ioi 0))
    (eq:∀x∈Ioi (0:ℝ),HasDerivAt (thermalFlux q v) (wt q x*(U x+v x)) x):
    ContinuousOn (action q v) (Ioi 0) ∧ ContinuousOn (excess q v) (Ioi 0):=by
  have dv:ContinuousOn (deriv v) (Ioi 0):=by
    intro x (p:0<x)
    have E:deriv v =ᶠ[𝓝 x] (fun t=>(y q t)^3*thermalFlux q v t-V t):=by
      filter_upwards [Ioi_mem_nhds p] with t ht
      unfold thermalFlux wt;field_simp [(scaled_inverse h ht).1.1.ne'] <;>ring
    have F:=(((scaled_inverse h p).2.continuousAt.pow 3).mul (eq x p).continuousAt).sub (vacuum_wave p).2.continuousAt
    exact (F.congr_of_eventuallyEq E).continuousWithinAt
  have cv:=D.continuousOn
  have cu:ContinuousOn U (Ioi 0):=fun x p=>(vacuum_wave p).1.continuousAt.continuousWithinAt
  have cd:ContinuousOn V (Ioi 0):=fun x p=>(vacuum_wave p).2.continuousAt.continuousWithinAt
  have w:ContinuousOn w0 (Ioi 0):=by
    intro x p
    exact (continuousAt_const.div (continuous_id.continuousAt.pow 3) (pow_ne_zero _ (show 0<x from p).ne')).continuousWithinAt
  have wt':ContinuousOn (wt q) (Ioi 0):=by
    intro x p
    exact (continuousAt_const.div ((scaled_inverse h p).2.continuousAt.pow 3) (pow_ne_zero _ (scaled_inverse h p).1.1.ne')).continuousWithinAt
  exact ⟨((w.const_mul (q^4)).mul ((cv.pow 2).add (dv.pow 2))).add ((contWeights h).1.mul (((cu.add cv).pow 2).add ((cd.add dv).pow 2))),
    (wt'.const_mul (q^4)).mul ((cv.pow 2).add (dv.pow 2))⟩
theorem regular_from_endwork {q:ℝ} {v:ℝ→ℝ} (h:0<q)
    (D:DifferentiableOn ℝ v (Ioi 0))
    (eq:∀x∈Ioi (0:ℝ),HasDerivAt (thermalFlux q v) (wt q x*(U x+v x)) x)
    (u:Tendsto v (𝓝[>] 0) (𝓝 0))
    (UV:Tendsto (C q v) (𝓝[>] 0) (𝓝 0)) (IR:Tendsto (C q v) atTop (𝓝 0)):
    Regular q v:=by
  let P:=fun x:ℝ=>C q v x+∫t in (0:ℝ)..x,B q t
  have F:∀x∈Ioi (0:ℝ),HasDerivAt P (action q v x+excess q v x) x:=by
    intro x hx;apply ((work_d_direct D eq hx).add (B_primitive_d h hx)).congr_deriv;ring
  have p0:P 0=0:=by simp [P,C]
  have U:Tendsto P (𝓝[>] 0) (𝓝 0):=by simpa only [add_zero] using UV.add (B_primitive_uv h)
  have uv:ContinuousWithinAt P (Ici 0) 0:=by
    have e : Ici (0:ℝ)=insert 0 (Ioi 0):=by ext x;simp only [mem_Ici,mem_insert_iff,mem_Ioi];exact ⟨fun h=>h.eq_or_lt.imp Eq.symm id,fun h=>h.elim (fun e=>e.ge) le_of_lt⟩
    rw [e,continuousWithinAt_insert_self];change Tendsto _ _ (𝓝 (P 0));rw [p0];exact U
  have G:Tendsto P atTop (𝓝 (∫t in Ioi (0:ℝ),B q t)):=by
    have L:Tendsto (fun x=>∫t in (0:ℝ)..x,B q t) atTop (𝓝 (∫t in Ioi (0:ℝ),B q t)):=intervalIntegral_tendsto_integral_Ioi 0 (dom_upper h) tendsto_id
    have Z:=IR.add L
    simp only [zero_add] at Z
    exact Z
  have I:=integrableOn_Ioi_deriv_of_nonneg uv F (fun x hx=>add_nonneg (relative_nonneg h hx v).1 (relative_nonneg h hx v).2) G
  have ⟨CA,CE⟩:=relative_cont h D eq
  have A:IntegrableOn (action q v) (Ioi 0):=by
    apply I.mono' (CA.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x p
    have N:=relative_nonneg h p v
    rw [Real.norm_eq_abs,abs_of_nonneg N.1];linarith [N.2]
  have E:IntegrableOn (excess q v) (Ioi 0):=by
    apply I.mono' (CE.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x p
    have N:=relative_nonneg h p v
    rw [Real.norm_eq_abs,abs_of_nonneg N.2];linarith [N.1]
  exact ⟨⟨D,u,A⟩,eq,E,UV,IR⟩
#print axioms regular_from_endwork
end AdS5CFT4.Gauge.ShearSpectral


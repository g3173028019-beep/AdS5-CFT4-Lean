import AdS5CFT4.Gauge.NullPlaneConvolution
/-! The actual compact cut convolution has true coordinate jets,
satisfies the physical normal Euler equation, and reaches the
specified bounded continuous compact cut at z=0. Linking those
jets to the original two-normal embedding makes the independent
boundary extension a genuine stationary HRT candidate, rather
than an arbitrary positive averaging kernel. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real Set Metric MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Moduli.LLM
def boundaryPoint (u v:ℝ):ℂ:=(u:ℂ)+(v:ℂ)*Complex.I
theorem boundaryPoint_re (u v:ℝ):(boundaryPoint u v).re=u:=by simp [boundaryPoint,Complex.mul_re]
theorem boundaryPoint_im (u v:ℝ):(boundaryPoint u v).im=v:=by simp [boundaryPoint,Complex.mul_im]
theorem cut_trace_eq {D:Set ℂ} (hD:MeasurableSet D) {bdy:ℂ→ℝ}
    (outside:∀p∉D,bdy p=0) (u v z:ℝ):
    cutField D bdy u v z=extension bdy z (boundaryPoint u v):=by
  unfold cutField extension
  rw [←integral_indicator hD]
  have H:=integral_sub_left_eq_self (fun p:ℂ=>poisson z p*bdy (boundaryPoint u v-p)) volume (boundaryPoint u v)
  rw [←H]
  apply integral_congr_ae
  filter_upwards with p
  rw [sub_sub_cancel,poisson_components,Complex.sub_re,Complex.sub_im,boundaryPoint_re,boundaryPoint_im]
  by_cases hp:p∈D
  · rw [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp,outside p hp,mul_zero]
theorem true_boundary_trace {D:Set ℂ} (hD:MeasurableSet D) {bdy:ℂ→ℝ}
    (B:Continuous bdy) (outside:∀p∉D,bdy p=0) {M:ℝ} (hM:0≤M) (bound:∀p,‖bdy p‖≤M)
    (u v:ℝ):Tendsto (cutField D bdy u v) (𝓝[>] (0:ℝ)) (𝓝 (bdy (boundaryPoint u v))) :=by
  apply (extension_boundary B hM bound (boundaryPoint u v)).congr
  exact fun z=>(cut_trace_eq hD outside u v z).symm
theorem cut_z_jets {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (u v:ℝ) {z:ℝ} (zp:0<z):
    HasDerivAt (fun s=>cutField D bdy u v s) (cutD D bdy u v z 0 0 1) z ∧
    HasDerivAt (fun s=>cutD D bdy u v s 0 0 1) (cutDD D bdy u v z 0 0 1) z:=by
  have H:=actual_kernel_integral_jets hD bd B u v 0 0 0 1 z (by simpa [AdS5CFT4.Moduli.LLM.shift] using zp)
  exact ⟨by simpa [cutField,cutD,J0,J1,track,AdS5CFT4.Moduli.LLM.shift] using H.1.2,
    by simpa [cutD,cutDD,J1,J2,track,AdS5CFT4.Moduli.LLM.shift] using H.2.2⟩
theorem cut_u_jets {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (u v:ℝ) {z:ℝ} (zp:0<z):
    HasDerivAt (fun s=>cutField D bdy s v z) (cutD D bdy u v z 1 0 0) u ∧
    HasDerivAt (fun s=>cutD D bdy s v z 1 0 0) (cutDD D bdy u v z 1 0 0) u:=by
  have H:=actual_kernel_integral_jets hD bd B 0 v z 1 0 0 u (by simpa [AdS5CFT4.Moduli.LLM.shift] using zp)
  have E(p:ℂ)(s:ℝ):-p.re+s=s-p.re:=by ring
  exact ⟨by simpa [cutField,cutD,J0,J1,track,AdS5CFT4.Moduli.LLM.shift,E] using H.1.2,
    by simpa [cutD,cutDD,J1,J2,track,AdS5CFT4.Moduli.LLM.shift,E] using H.2.2⟩
theorem cut_v_jets {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (u v:ℝ) {z:ℝ} (zp:0<z):
    HasDerivAt (fun s=>cutField D bdy u s z) (cutD D bdy u v z 0 1 0) v ∧
    HasDerivAt (fun s=>cutD D bdy u s z 0 1 0) (cutDD D bdy u v z 0 1 0) v:=by
  have H:=actual_kernel_integral_jets hD bd B u 0 z 0 1 0 v (by simpa [AdS5CFT4.Moduli.LLM.shift] using zp)
  have E(p:ℂ)(s:ℝ):-p.im+s=s-p.im:=by ring
  exact ⟨by simpa [cutField,cutD,J0,J1,track,AdS5CFT4.Moduli.LLM.shift,E] using H.1.2,
    by simpa [cutD,cutDD,J1,J2,track,AdS5CFT4.Moduli.LLM.shift,E] using H.2.2⟩
theorem true_cut_weighted_divergence {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (u v:ℝ) {z:ℝ} (zp:0<z):
    deriv (fun s=>flux (cutD D bdy u v s 0 0 1) s) z+
    deriv (fun s=>flux (cutD D bdy s v z 1 0 0) z) u+
    deriv (fun s=>flux (cutD D bdy u s z 0 1 0) z) v=0:=by
  rw [actual_weighted_divergence zp (cut_z_jets hD bd B u v zp).2 (cut_u_jets hD bd B u v zp).2
    (cut_v_jets hD bd B u v zp).2,cut_PDE hD bd B u v zp,mul_zero]
def cutGraph (D:Set ℂ) (bdy:ℂ→ℝ) (q:World):ℝ:=cutField D bdy (q 1) (q 2) (q 0)
def cutGradient (D:Set ℂ) (bdy:ℂ→ℝ) (q:World) (i:Fin 3):ℝ:=
  if i=0 then cutD D bdy (q 1) (q 2) (q 0) 0 0 1 else if i=1 then cutD D bdy (q 1) (q 2) (q 0) 1 0 0
  else cutD D bdy (q 1) (q 2) (q 0) 0 1 0
theorem actual_cut_gradient {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) (q:World) (zp:0<q 0) (i:Fin 3):
    HasDerivAt (fun s=>cutGraph D bdy (AdS5CFT4.Gauge.NullPlane.shift q i s)) (cutGradient D bdy q i) 0:=by
  fin_cases i
  · have H:=(cut_z_jets hD bd B (q 1) (q 2) zp).1.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 0)) (by simp)
    simpa [cutGraph,cutGradient,AdS5CFT4.Gauge.NullPlane.shift,Function.comp_def] using H
  · have H:=(cut_u_jets hD bd B (q 1) (q 2) zp).1.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 1)) (by simp)
    simpa [cutGraph,cutGradient,AdS5CFT4.Gauge.NullPlane.shift,Function.comp_def] using H
  · have H:=(cut_v_jets hD bd B (q 1) (q 2) zp).1.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (q 2)) (by simp)
    simpa [cutGraph,cutGradient,AdS5CFT4.Gauge.NullPlane.shift,Function.comp_def] using H
theorem selected_cut_area {D:Set ℂ} {R:ℝ} (hD:MeasurableSet D) (bd:D⊆closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ} (B:Continuous bdy) {L:ℝ} (lp:0<L) (q:World) (zp:0<q 0):
    physicalArea L (cutGraph D bdy) (fun _=>0) q=L^3/(q 0)^3:=
  null_area_density lp zp (actual_cut_gradient hD bd B q zp)
#print axioms true_boundary_trace
#print axioms true_cut_weighted_divergence
#print axioms selected_cut_area
end AdS5CFT4.Gauge.NullPlane


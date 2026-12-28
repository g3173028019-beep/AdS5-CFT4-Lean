import AdS5CFT4.Moduli.LLMHalfPlaneMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Genuine deterministic smooth-edge blowup of an arbitrary
measurable LLM droplet. The local boundary is a graph in an
orthonormal Cartesian frame and is differentiable with horizontal
tangent at the chosen origin. Far-away geometry is unrestricted.
Each fixed positive scaled height is probed by integrable kernels. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Set Filter MeasureTheory
open scoped Topology

structure Edge where
  region:Set ℂ
  meas:MeasurableSet region
  graph:ℝ→ℝ
  g0:graph 0=0
  horizontal:HasDerivAt graph 0 0
  radius:ℝ
  radius_pos:0<radius
  local_graph:∀q:ℂ,‖q‖<radius→(q∈region↔q.im<graph q.re)

def zoom(E:Edge)(a:ℝ):Set ℂ:={q| ((a:ℂ)*q)∈E.region}
theorem zoom_meas(E:Edge)(a:ℝ):MeasurableSet (zoom E a):=
  (continuous_const.mul continuous_id).measurable E.meas

theorem graph_slope(E:Edge)(q:ℂ):
    Tendsto (fun a:ℝ=>E.graph (a*q.re)/a) (𝓝[>] 0) (𝓝 0):=by
  have J:HasDerivAt (fun a:ℝ=>a*q.re) q.re 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const q.re
  have H:HasDerivAt (fun a:ℝ=>E.graph (a*q.re)) 0 0:=by
    have K:HasDerivAt E.graph 0 ((0:ℝ)*q.re):=by simpa using E.horizontal
    have M:=K.comp 0 J
    simpa only [zero_mul,Function.comp_def] using M
  have T:=H.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have F:slope (fun a:ℝ=>E.graph (a*q.re)) 0=(fun a:ℝ=>E.graph (a*q.re)/a):=by
    funext a;simp [slope_def_field,E.g0]
  rwa [F] at T

theorem local_zoom(E:Edge)(q:ℂ)(hn:q.im≠0):
    ∀ᶠ a in 𝓝[>] (0:ℝ), (q∈zoom E a↔q∈black):=by
  have T:Tendsto (fun a:ℝ=>‖(a:ℂ)*q‖) (𝓝[>]0) (𝓝 0):=by
    have C:Continuous (fun a:ℝ=>‖(a:ℂ)*q‖):=by fun_prop
    have H:=C.continuousAt (x:=(0:ℝ)) |>.tendsto
    -- use only the ordinary right restriction
    simpa using H.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have N:=T.eventually_lt_const E.radius_pos
  rcases lt_or_gt_of_ne hn with H|H
  · filter_upwards [N,self_mem_nhdsWithin,(graph_slope E q).eventually_const_lt H] with a A ap B
    have ap':0<a:=ap
    have L:=E.local_graph ((a:ℂ)*q) A
    unfold zoom black
    change ((a:ℂ)*q)∈E.region↔q.im<0
    rw [L]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,zero_add,sub_zero]
    have B':a*q.im<E.graph (a*q.re):=by
      have C: q.im*a<E.graph (a*q.re):=(lt_div_iff₀ ap').1 B
      simpa [mul_comm] using C
    simp [B',H]
  · filter_upwards [N,self_mem_nhdsWithin,(graph_slope E q).eventually_lt_const H] with a A ap B
    have ap':0<a:=ap
    have L:=E.local_graph ((a:ℂ)*q) A
    unfold zoom black
    change ((a:ℂ)*q)∈E.region↔q.im<0
    rw [L]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,zero_add,sub_zero]
    have B':E.graph (a*q.re)<a*q.im:=by
      have C:E.graph (a*q.re)<q.im*a:=(div_lt_iff₀ ap').1 B
      simpa [mul_comm] using C
    simp [not_lt_of_gt B',not_lt_of_gt H]

theorem plane_line_null(w:ℂ):∀ᵐ p:ℂ,(w-p).im≠0:=by
  let L:Set (ℝ×ℝ):=univ×ˢ {w.im}
  have N:(volume:Measure (ℝ×ℝ)) L=0:=by
    rw [Measure.volume_eq_prod]
    simp [L,Measure.prod_prod]
  have M:MeasurableSet L:=by
    rw [show L=((Prod.snd : ℝ×ℝ→ℝ) ⁻¹' {w.im}) by ext p; simp [L]]
    exact measurable_snd (measurableSet_singleton _)
  have Q:volume (Complex.measurableEquivRealProd ⁻¹' L)=0:=
    (Complex.volume_preserving_equiv_real_prod.measure_preimage M.nullMeasurableSet).trans N
  have A:∀ᵐ p:ℂ,p∉Complex.measurableEquivRealProd ⁻¹' L:=ae_iff.mpr (by
    simp only [not_not]
    change volume (Complex.measurableEquivRealProd ⁻¹' L)=0
    exact Q)
  filter_upwards [A] with p P
  simpa [L,Complex.sub_im,sub_eq_zero,eq_comm] using P

theorem zoom_probe(E:Edge)(w:ℂ)(f:ℂ→ℝ)(fi:Integrable f):
    Tendsto (fun a=>∫p in seen (zoom E a) w,f p) (𝓝[>]0)
      (𝓝 (∫p in seen black w,f p)):=by
  simp_rw [←integral_indicator (seen_meas (zoom_meas E _) w),←integral_indicator (seen_meas black_meas w)]
  apply tendsto_integral_filter_of_dominated_convergence (fun p:ℂ=>‖f p‖)
  · exact Eventually.of_forall (fun a=>fi.aestronglyMeasurable.indicator (seen_meas (zoom_meas E a) w))
  · apply Eventually.of_forall
    intro a
    apply Eventually.of_forall
    intro p
    by_cases P:p∈seen (zoom E a) w <;>simp [P]
  · exact fi.norm
  · filter_upwards [plane_line_null w] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [local_zoom E (w-p) hp] with a A
    have T:p∈seen (zoom E a) w↔p∈seen black w:=A
    by_cases P:p∈seen black w
    · simp [P,T.mpr P]
    · have N: p∉seen (zoom E a) w:=fun Q=>P (T.mp Q)
      simp [P,N]

theorem z_zoom(E:Edge)(w:ℂ){y:ℝ}(yp:0<y):
    Tendsto (fun a=>zfield (zoom E a) w y) (𝓝[>]0) (𝓝 (zfield black w y)):=
  (zoom_probe E w (K y) (K_int yp)).const_sub _

theorem X_zoom(E:Edge)(w:ℂ){y:ℝ}(yp:0<y):
    Tendsto (fun a=>fieldX (zoom E a) w y) (𝓝[>]0) (𝓝 (fieldX black w y)):=
  zoom_probe E w _ (connection_kernels yp).1
theorem Y_zoom(E:Edge)(w:ℂ){y:ℝ}(yp:0<y):
    Tendsto (fun a=>fieldY (zoom E a) w y) (𝓝[>]0) (𝓝 (fieldY black w y)):=
  zoom_probe E w _ (connection_kernels yp).2

#print axioms graph_slope
#print axioms local_zoom
#print axioms plane_line_null
#print axioms zoom_probe
#print axioms z_zoom
end AdS5CFT4.Moduli.LLM.HalfPlane

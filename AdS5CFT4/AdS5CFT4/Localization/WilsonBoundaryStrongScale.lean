import AdS5CFT4.Localization.WilsonBoundaryStrongRemainder
/-! Exact original quarter-arc to moving half-line change of
variables v=8πg t. Neither sin(t) replacement nor extension to
infinity is made before controlling the true integrand. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def arcScale(g:ℝ):ℝ:=8*π*g
def arg(g v:ℝ):ℝ:=arcScale g*Real.sin (v/arcScale g)
def scaledCore(g a v:ℝ):ℝ:=
  (4*a*B (delta g a))/(arg g v^2+(2*π*a)^2)*remLog (arg g v)
def scaledRem(g a:ℝ)(v:ℝ):ℝ:=
  (Ioc 0 (arcScale g*(π/2))).indicator (scaledCore g a) v
def limitCore(a v:ℝ):ℝ:=4*a/(v^2+(2*π*a)^2)*remLog v

lemma arc_pos{g:ℝ}(G:0<g):0<arcScale g:=by unfold arcScale;positivity
lemma arg_scale{g:ℝ}(G:0<g)(t:ℝ):arg g (arcScale g*t)=arcScale g*Real.sin t:=by
  unfold arg
  rw [mul_div_cancel_left₀ t (arc_pos G).ne']
lemma scale_density{g a:ℝ}(G:0<g)(A:0<a)(t:ℝ):
    arcScale g*scaledCore g a (arcScale g*t)=2/π*(narrow (delta g a) (Real.sin t)*remLog (8*π*g*Real.sin t)):=by
  unfold scaledCore
  rw [arg_scale G]
  unfold arcScale narrow
  change _=2/π*(delta g a*B (delta g a)/(delta g a^2+Real.sin t^2)*remLog (8*π*g*Real.sin t))
  have D:=delta_pos G A
  have K:(8*π*g*Real.sin t)^2+(2*π*a)^2=(8*π*g)^2*(delta g a^2+Real.sin t^2):=by
    unfold delta
    field_simp [G.ne']
    ring
  rw [K]
  have N:delta g a^2+Real.sin t^2≠0:=by positivity
  unfold delta
  field_simp [Real.pi_ne_zero,G.ne',N]
  <;> ring

theorem rem_scaled{g a:ℝ}(G:0<g)(A:0<a):
    rem g a=∫v in Ioi (0:ℝ),scaledRem g a v:=by
  unfold scaledRem
  rw [integral_indicator (μ:=volume.restrict (Ioi 0)) measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (0:ℝ) (arcScale g*(π/2)) ⊆ Ioi 0 from Ioc_subset_Ioi_self),
    ←intervalIntegral.integral_of_le (by positivity [arc_pos G])]
  have H:=intervalIntegral.integral_comp_mul_left (f:=scaledCore g a) (a:=0) (b:=π/2) (arc_pos G).ne'
  simp only [mul_zero,smul_eq_mul] at H
  have E:(∫t in (0:ℝ)..π/2,arcScale g*scaledCore g a (arcScale g*t))=
      (∫t in (0:ℝ)..arcScale g*(π/2),scaledCore g a t):=by
    rw [intervalIntegral.integral_const_mul,H,←mul_assoc,mul_inv_cancel₀ (arc_pos G).ne',one_mul]
  rw [←E]
  simp_rw [scale_density G A,intervalIntegral.integral_const_mul]
  rfl

lemma arc_top:Tendsto arcScale atTop atTop:=by
  unfold arcScale
  exact (tendsto_const_mul_atTop_of_pos (by positivity)).mpr tendsto_id

lemma arg_limit{v:ℝ}(V:0<v):Tendsto (fun g:ℝ=>arg g v) atTop (𝓝 v):=by
  have H:Tendsto (fun g:ℝ=>v/arcScale g) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using arc_top.inv_tendsto_atTop.const_mul v
  have J:Tendsto (fun g:ℝ=>v/arcScale g) atTop (𝓝[≠] 0):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨H,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    exact div_ne_zero V.ne' (arc_pos G).ne'
  have S:=((Real.tendsto_sin_div_nhdsNE_zero.comp J).const_mul v)
  rw [mul_one] at S
  apply S.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  change v*(Real.sin (v/arcScale g)/(v/arcScale g))=arg g v
  unfold arg
  field_simp [V.ne',(arc_pos G).ne']
  <;> ring

lemma B_delta_limit(a:ℝ):Tendsto (fun g:ℝ=>B (delta g a)) atTop (𝓝 1):=by
  have U:Tendsto (fun g:ℝ=>4*g) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:0<(4:ℝ))).mpr tendsto_id
  have D:Tendsto (fun g:ℝ=>delta g a) atTop (𝓝 0):=by unfold delta;simpa [div_eq_mul_inv] using U.inv_tendsto_atTop.const_mul a
  have C:Continuous B:=Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  simpa [B,Function.comp_def] using C.continuousAt.tendsto.comp D

lemma scaled_point {a v:ℝ}(A:0<a)(V:0<v):
    Tendsto (fun g:ℝ=>scaledRem g a v) atTop (𝓝 (limitCore a v)):=by
  have J:Tendsto (fun g:ℝ=>arg g v^2+(2*π*a)^2) atTop (𝓝 (v^2+(2*π*a)^2)):=(arg_limit V).pow 2 |>.add_const _
  have H:=(((B_delta_limit a).const_mul (4*a)).div J (by positivity)).mul (remLog_cont.continuousAt.tendsto.comp (arg_limit V))
  rw [mul_one] at H
  apply H.congr'
  have K:Tendsto (fun g:ℝ=>arcScale g*(π/2)) atTop atTop:=(tendsto_mul_const_atTop_of_pos (by positivity)).mpr arc_top
  filter_upwards [K.eventually_ge_atTop v] with g G
  unfold scaledRem scaledCore
  rw [indicator_of_mem (show v∈Ioc 0 (arcScale g*(π/2)) from ⟨V,G⟩)]
  rfl

#print axioms rem_scaled
#print axioms scaled_point
end AdS5CFT4.Localization.BoundaryDressing

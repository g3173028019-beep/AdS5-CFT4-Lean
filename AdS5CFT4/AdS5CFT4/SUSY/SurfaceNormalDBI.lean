import AdS5CFT4.SUSY.SurfaceNormalMetric
/-! Actual DBI quadratic read via the exact determinant polynomial
in the squared fluctuation amplitude. Unlike a metric-trace
assertion, this takes the true determinant and positive root
and proves the local derivative at zero. The AdS C4 pullback
is unchanged in these purely S5 normal directions; its unit
gauge choice without mixed S5 legs is physical input. -/
noncomputable section
open Matrix BigOperators Real Filter
open scoped Topology
namespace AdS5CFT4.SUSY.SurfaceNormal
open AdS5CFT4.Moduli.ProbeGrad (Mat principalCubic exact_det_grad_polynomial)
def detN(c s:ℝ)(x:X)(p:Jets):ℝ:=(1+s • mixed c s x p :Mat).det
def coeff2(M:Mat):ℝ:=(M.trace^2-(M*M).trace)/2
def rem(c s:ℝ)(x:X)(p:Jets):ℝ:=
 let M:=mixed c s x p
 M.trace+s*coeff2 M+s^2*principalCubic M+s^3*M.det
lemma det0(c:ℝ)(x:X)(p:Jets):detN c 0 x p=1:=by simp [detN]
lemma rem0(c:ℝ)(x:X)(p:Jets):rem c 0 x p=(mixed c 0 x p).trace:=by simp [rem]
lemma det_exact(c s:ℝ)(x:X)(p:Jets):detN c s x p=1+s*rem c s x p:=by
 unfold detN rem coeff2
 rw [exact_det_grad_polynomial]
 ring
lemma mixed_cont(c:ℝ)(x:X)(p:Jets):ContinuousAt (fun s=>mixed c s x p) 0:=by
 let g(s:ℝ):ℝ:=s/(1-s*dot x x)
 have D:ContinuousAt (fun s:ℝ=>1-s*dot x x) 0:=by fun_prop
 have G:ContinuousAt g 0:=continuousAt_id.div D (by change (1:ℝ)-0*dot x x≠0; simp)
 change ContinuousAt (fun s=>c⁻¹ • (AdS5CFT4.Moduli.CoulombDilaton.η*(A x p+g s • B x p))) 0
 fun_prop
lemma rem_cont(c:ℝ)(x:X)(p:Jets):ContinuousAt (fun s=>rem c s x p) 0:=by
 have H:=mixed_cont c x p
 have P:Continuous (fun M:Mat=>principalCubic M):=by
  unfold principalCubic
  fun_prop
 have C:Continuous (fun M:Mat=>coeff2 M):=by unfold coeff2;fun_prop
 have T:Continuous (fun M:Mat=>M.trace):=by fun_prop
 have K:Continuous (fun M:Mat=>M.det):=by fun_prop
 have hp:=P.continuousAt.comp H
 have hc:=C.continuousAt.comp H
 have ht:=T.continuousAt.comp H
 have hd:=K.continuousAt.comp H
 unfold rem
 exact ((ht.add (continuousAt_id.mul hc)).add ((continuousAt_id.pow 2).mul hp)).add ((continuousAt_id.pow 3).mul hd)

theorem determinant_jet(c:ℝ)(x:X)(p:Jets):HasDerivAt (fun s=>detN c s x p) (mixed c 0 x p).trace 0:=by
 rw [hasDerivAt_iff_tendsto_slope_zero,←rem0]
 have H: Tendsto (fun s=>rem c s x p) (𝓝[≠] (0:ℝ)) (𝓝 (rem c 0 x p)):=(rem_cont c x p).continuousWithinAt.tendsto
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 have nz:t≠0:=ht
 simp only [zero_add,det0,smul_eq_mul,det_exact,add_sub_cancel_left]
 field_simp <;>ring

def density(c s:ℝ)(x:X)(p:Jets):ℝ:=Real.sqrt (-(metricS c s x p).det)
theorem density_exact {c:ℝ}(hc:0<c)(s:ℝ)(x:X)(p:Jets):density c s x p=c^2*Real.sqrt (detN c s x p):=by
 unfold density
 rw [det_read hc.ne',←detN,Real.sqrt_mul (by positivity),show c^4=(c^2)^2 by ring,Real.sqrt_sq (by positivity)]
theorem physical_quadratic {c:ℝ}(hc:0<c)(x:X)(p:Jets):
 HasDerivAt (fun s=>density c s x p) (c/2*kinetic x p) 0:=by
 have D:HasDerivAt (fun s=>Real.sqrt (detN c s x p)) ((mixed c 0 x p).trace/(2*Real.sqrt (detN c 0 x p))) 0:=
  (determinant_jet c x p).sqrt (by rw [det0];norm_num)
 have H:=D.const_mul (c^2)
 convert H using 1
 · funext t;exact density_exact hc t x p
 · rw [det0,Real.sqrt_one,trace_read hc.ne']
   field_simp [hc.ne'] <;>ring
#print axioms determinant_jet
#print axioms physical_quadratic
end AdS5CFT4.SUSY.SurfaceNormal

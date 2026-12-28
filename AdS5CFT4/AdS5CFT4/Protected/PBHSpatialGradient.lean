import AdS5CFT4.Protected.PBHWeightLimit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Spatial derivative of the *actual* PBH radial integral.
The regularity structure explicitly requires genuine derivatives
of inverse metric times σ-gradient along actual boundary paths,
and their joint continuity; these are the appropriate local
smoothness assumptions for the second FG coefficient. Compact
radial/coordinate rectangles bound each derivative, justifying
actual differentiation under the integral rather than asserting
interchange or Taylor coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real MeasureTheory Finset Set Filter
open scoped Topology
structure GradRegular(D:LocalFG) where
  G:ℝ→X→B→B→ℝ
  actual:∀r x i k t,HasDerivAt (fun s=>grad D r (shift x k s) i) (G r (shift x k t) i k) t
  joint:∀x i k,Continuous (fun p:ℝ×ℝ=>G p.1 (shift x k p.2) i k)
lemma shift_zero(x:X)(i:B):shift x i 0=x:=by ext j;simp [shift]
lemma G_cont(D:LocalFG)(H:GradRegular D)(x:X)(i k:B):Continuous (fun r=>H.G r x i k):=by
  have J:Continuous (fun r:ℝ=>H.G r (shift x k 0) i k):=(H.joint x i k).comp (continuous_id.prodMk continuous_const)
  simpa [shift_zero] using J
lemma actual_grad_spatial(D:LocalFG)(H:GradRegular D)(r:ℝ)(x:X)(i k:B):
    Dx (fun y=>grad D r y i) x k=H.G r x i k:=by
  exact (H.actual r x i k 0).deriv.trans (by rw [shift_zero])

def XiT_spatial(D:LocalFG)(H:GradRegular D)(z:ℝ)(x:X)(i k:B):ℝ:=∫r in (0:ℝ)..z,r*H.G r x i k

theorem actual_Xi_spatial_jet(D:LocalFG)(H:GradRegular D)(z:ℝ)(hz:0<z)(x:X)(i k:B):
    HasDerivAt (fun t=>XiT D z (shift x k t) i) (XiT_spatial D H z x i k) 0:=by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 z)
  have F(t:ℝ):Continuous (fun r:ℝ=>r*grad D r (shift x k t) i):=continuous_id.mul (grad_cont D _ _)
  have G:Continuous (fun r:ℝ=>r*H.G r x i k):=continuous_id.mul (G_cont D H x i k)
  have GC:Continuous (fun p:ℝ×ℝ=>p.1*H.G p.1 (shift x k p.2) i k):=continuous_fst.mul (H.joint x i k)
  obtain ⟨C,BC⟩:=((isCompact_Icc (a:=(0:ℝ)) (b:=z)).prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).exists_bound_of_continuousOn GC.continuousOn
  unfold XiT XiT_spatial
  simp_rw [intervalIntegral.integral_of_le hz.le]
  change HasDerivAt (fun t=>∫r,r*grad D r (shift x k t) i ∂μ) (∫r,r*H.G r x i k ∂μ) 0
  have HM:Integrable (fun r:ℝ=>r*grad D r (shift x k 0) i) μ:=by
    exact ((F 0).intervalIntegrable 0 z).1
  have J:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t r=>r*grad D r (shift x k t) i) (F':=fun t r=>r*H.G r (shift x k t) i k)
    (s:=Ioo (-1:ℝ) 1) (bound:=fun _=>C) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t=>(F t).aestronglyMeasurable) HM
    (by simpa [shift_zero] using G.aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
        intro t ht;exact BC (r,t) ⟨⟨hr.1.le,hr.2⟩,⟨ht.1.le,ht.2.le⟩⟩)
    (integrable_const _)
    (by filter_upwards with r;intro t _;exact (H.actual r x i k t).const_mul r)
  simpa [shift_zero] using J.2

theorem actual_Xi_spatial(D:LocalFG)(H:GradRegular D)(z:ℝ)(hz:0<z)(x:X)(i k:B):
    Dx (fun y=>XiT D z y i) x k=XiT_spatial D H z x i k:=(actual_Xi_spatial_jet D H z hz x i k).deriv

theorem XiT_spatial_leading(D:LocalFG)(H:GradRegular D)(x:X)(i k:B):
    Tendsto (fun z:ℝ=>Dx (fun y=>XiT D z y i) x k/z^2) (𝓝[>] 0) (𝓝 (H.G 0 x i k/2)):=by
  have J:=actual_weighted_limit (fun r=>H.G r x i k) (G_cont D H x i k)
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  rw [actual_Xi_spatial D H z hz x i k,XiT_spatial]
#print axioms actual_grad_spatial
#print axioms actual_Xi_spatial
#print axioms XiT_spatial_leading
end AdS5CFT4.Protected.PBH

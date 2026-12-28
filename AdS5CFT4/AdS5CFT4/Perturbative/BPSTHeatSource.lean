import AdS5CFT4.Perturbative.BPSTHeatMass
import AdS5CFT4.Protected.ShearChordPointSource

/-! # Point-source data for the actual transverse heat propagator

Normalize on the full unit H³ hyperboloid, including arbitrary angular
tests. Positive geodesic volume plus the exact cosh-distance moment yields
a genuine point mass as diffusion time vanishes, not just a radial PDE. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter MeasureTheory Set Metric AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.ShearChord
open scoped Topology

theorem shell_nonneg {t r:ℝ} (T:0<t) (R:0<r):0≤shell t r:=by
  unfold shell heat;have H:=sinh_pos_iff.mpr R;positivity

theorem test_error {t:ℝ} (T:0<t) (f:ℝ→ℝ) (M:Measurable f) {B:ℝ} (U:∀r,|f r|≤B)
    (v a:ℝ) (A:∀r,0<r→|f r-f 0|≤v+a*(cosh r-1)):
    |(∫r in Ioi (0:ℝ),f r*shell t r)-f 0|≤v+a*(exp (3*t)-1):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have G:Integrable (shell t) μ:=(true_mass T).1.integrableOn
  have J:Integrable (fun r=>f r*shell t r) μ:=G.bdd_mul M.aestronglyMeasurable (Eventually.of_forall (fun r=>by simpa only [norm_eq_abs] using U r))
  have S:Integrable (fun r=>cosh r*shell t r) μ:=(hyperbolic_moment T).1.integrableOn
  let err:=fun r=>f r*shell t r-f 0*shell t r
  let dom:=fun r=>v*shell t r+a*(cosh r*shell t r-shell t r)
  have I:Integrable err μ:=J.sub (G.const_mul _)
  have K:Integrable dom μ:=(G.const_mul v).add ((S.sub G).const_mul a)
  have H:∀ᵐr ∂μ,|err r|≤dom r:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    have P:=shell_nonneg T hr;unfold err dom;rw [←sub_mul,abs_mul,abs_of_nonneg P]
    exact (mul_le_mul_of_nonneg_right (A r hr) P).trans_eq (by ring)
  have X:= (abs_integral_le_integral_abs (μ:=μ) (f:=err)).trans (integral_mono_ae I.abs K H)
  have Q:(∫r,err r ∂μ)=(∫r in Ioi (0:ℝ),f r*shell t r)-f 0:=by
    unfold err;rw [integral_sub J (G.const_mul _),integral_const_mul];simp [μ,(true_mass T).2]
  have V:(∫r,dom r ∂μ)=v+a*(exp (3*t)-1):=by
    have W:Integrable (fun r=>a*(cosh r*shell t r-shell t r)) μ:=(S.sub G).const_mul a
    unfold dom;rw [integral_add (G.const_mul v) W,integral_const_mul,integral_const_mul,integral_sub S G];simp [μ,(true_mass T).2,(hyperbolic_moment T).2]
  rwa [Q,V] at X

theorem radial_atom (f:ℝ→ℝ) (M:Measurable f) (C:ContinuousAt f 0) {B:ℝ} (U:∀r,|f r|≤B):
    Tendsto (fun t=>∫r in Ioi (0:ℝ),f r*shell t r) (𝓝[>] 0) (𝓝 (f 0)):=by
  apply Metric.tendsto_nhds.mpr;intro ε E
  obtain ⟨d,D,A⟩:=Metric.continuousAt_iff.mp C (ε/2) (half_pos E)
  have S:0<cosh d-1:=sub_pos.mpr (one_lt_cosh.mpr D.ne')
  let a:=2*B/(cosh d-1)
  have B0:=le_trans (abs_nonneg _) (U 0)
  have AP:0≤a:=div_nonneg (by positivity) S.le
  have H (r:ℝ) (R:0<r):|f r-f 0|≤ε/2+a*(cosh r-1):=by
    rcases lt_or_ge r d with h|h
    · have K:=A (x:=r) (by simpa [dist_zero_right,norm_eq_abs,abs_of_pos R] using h)
      rw [Real.dist_eq] at K
      have N:=mul_nonneg AP (sub_nonneg.mpr (one_le_cosh r));linarith
    · have K:cosh d≤cosh r:=cosh_le_cosh.mpr (by simpa only [abs_of_pos R,abs_of_pos D] using h)
      have L:2*B=a*(cosh d-1):=by unfold a;field_simp [S.ne']
      have U':=mul_le_mul_of_nonneg_left (sub_le_sub_right K 1) AP
      linarith [abs_sub (f r) (f 0),U r,U 0]
  have K:Continuous (fun t:ℝ=>ε/2+a*(exp (3*t)-1)):=by fun_prop
  have L:∀ᶠ t in 𝓝[>] (0:ℝ),ε/2+a*(exp (3*t)-1)<ε:=by
    have hin:ε/2+a*(exp (3*0)-1)<ε:=by simpa using half_lt_self E
    exact (K.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds (Iio_mem_nhds hin)
  filter_upwards [L,self_mem_nhdsWithin] with t h T
  rw [Real.dist_eq];exact (test_error T f M U _ _ H).trans_lt h

abbrev Ambient:=ℝ×E 3
def origin:Ambient:=(1,0)
def hyperPoint (r:ℝ) (n:Unit3):Ambient:=(cosh r,sinh r • (n:E 3))
def angularMean (f:Ambient→ℝ) (r:ℝ):=(∫n:Unit3,f (hyperPoint r n) ∂surf)/(4*π)
theorem sphereArea:surf.real univ=4*π:=by
  rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ (E 3)=3 by simp [E],Measure.real,EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (show 0≤π*4/3 by positivity)];ring

theorem full_point_source (f:Ambient→ℝ) (C:Continuous f) {B:ℝ} (U:∀x,|f x|≤B):
    Tendsto (fun t=>∫r in Ioi (0:ℝ),angularMean f r*shell t r) (𝓝[>] 0) (𝓝 (f origin)):=by
  have K:Continuous (fun p:ℝ×Unit3=>f (hyperPoint p.1 p.2)):=by unfold hyperPoint;fun_prop
  have A:Continuous (angularMean f):=by
    apply Continuous.div_const;simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ:=surf) (f:=fun r n=>f (hyperPoint r n)) K (s:=univ) isCompact_univ
  have M:angularMean f 0=f origin:=by
    unfold angularMean;have W:∀n:Unit3,hyperPoint 0 n=origin:=by intro n;simp [hyperPoint,origin]
    simp_rw [W];rw [integral_const,sphereArea,smul_eq_mul];field_simp [pi_ne_zero]
  have b (r:ℝ):|angularMean f r|≤B:=by
    have G:Integrable (fun n:Unit3=>f (hyperPoint r n)) surf:=by
      apply (integrable_const (μ:=surf) B).mono'; · exact (show Continuous (fun n:Unit3=>f (hyperPoint r n)) by unfold hyperPoint;fun_prop).aestronglyMeasurable
      filter_upwards with n;exact U _
    have J: (∫n:Unit3,|f (hyperPoint r n)| ∂surf)≤∫_:Unit3,B ∂surf:=integral_mono G.abs (integrable_const _) (fun _=>U _)
    unfold angularMean;rw [abs_div,abs_of_pos (by positivity:0<4*π),div_le_iff₀ (by positivity)]
    rw [integral_const,sphereArea,smul_eq_mul,mul_comm] at J;exact abs_integral_le_integral_abs.trans J
  rw [←M];exact radial_atom _ A.measurable A.continuousAt b

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.full_point_source

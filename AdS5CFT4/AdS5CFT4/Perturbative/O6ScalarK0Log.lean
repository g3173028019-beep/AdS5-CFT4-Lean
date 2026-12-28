import AdS5CFT4.Perturbative.O6ScalarSpectralWeight
import AdS5CFT4.Moduli.BFMixedLog
/-! Actual selected center-of-mass rapidity integral and the
small-mass log, reusing the independently checked positive
cosh integral representation and precise logarithmic endpoint
of the radial modified Bessel K0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Strong
open Real MeasureTheory Set Filter
open scoped Topology
open AdS5CFT4.Moduli.BFMixed

theorem K0_antitone_pos {p q:ℝ}(hp:0<p)(h:p≤q):K0 q≤K0 p:=by
  unfold K0 Kmoment
  exact integral_mono (moment_integrable 0 (hp.trans_le h)) (moment_integrable 0 hp)
    (moment_mono 0 h)

theorem K0_contAt_pos {p:ℝ}(hp:0<p):ContinuousAt K0 p:=
  (measured_moment_derivative 0 hp).continuousAt

def scalarGraph(z:ℝ):ℝ:=∫θ:ℝ,spectralWeight θ*K0 (2*z*cosh (θ/2))

theorem scalarGraph_density_cont(z:ℝ)(hz:0<z):
    Continuous (fun θ:ℝ=>spectralWeight θ*K0 (2*z*cosh (θ/2))):=by
  apply spectralWeight_cont.mul
  apply continuous_iff_continuousAt.mpr
  intro θ
  have H:ContinuousAt K0 (2*z*cosh (θ/2)):=K0_contAt_pos (by positivity)
  have C:ContinuousAt (fun x:ℝ=>2*z*cosh (x/2)) θ:=by fun_prop
  exact ContinuousAt.comp' (f:=fun x:ℝ=>2*z*cosh (x/2)) H C

theorem scalarGraph_L1(z:ℝ)(hz:0<z):
    Integrable (fun θ:ℝ=>spectralWeight θ*K0 (2*z*cosh (θ/2))):=by
  apply (spectralWeight_L1.mul_const (K0 (2*z))).mono'
    (scalarGraph_density_cont z hz).aestronglyMeasurable
  filter_upwards with θ
  have A:0≤K0 (2*z*cosh (θ/2)):=(positive_K0 (by positivity)).le
  rw [Real.norm_of_nonneg (mul_nonneg (spectralWeight_nonneg θ) A)]
  apply mul_le_mul_of_nonneg_left _ (spectralWeight_nonneg θ)
  apply K0_antitone_pos (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_cosh _)

def scalarPairDensity(z:ℝ)(p:ℝ×ℝ):ℝ:=
  spectralWeight p.1*exp (-(2*z*cosh (p.1/2))*cosh p.2)

abbrev cmMeasure:Measure (ℝ×ℝ):=volume.prod (volume.restrict (Ioi 0))

theorem scalarPairDensity_L1(z:ℝ)(hz:0<z):Integrable (scalarPairDensity z) cmMeasure:=by
  have G:IntegrableOn (fun η:ℝ=>exp (-(2*z)*cosh η)) (Ioi 0):=by
    have E:moment 0 (2*z)=(fun η:ℝ=>exp (-(2*z)*cosh η)):=by funext η;simp [moment]
    rw [←E]
    exact moment_integrable 0 (show 0<2*z by positivity)
  have C:Continuous (scalarPairDensity z):=by
    unfold scalarPairDensity
    apply (spectralWeight_cont.comp continuous_fst).mul
    fun_prop
  apply (spectralWeight_L1.mul_prod G).mono' C.aestronglyMeasurable
  filter_upwards with p
  unfold scalarPairDensity
  rw [Real.norm_of_nonneg (mul_nonneg (spectralWeight_nonneg _) (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (spectralWeight_nonneg _)
  apply exp_le_exp.mpr
  have A:=mul_le_mul_of_nonneg_left (one_le_cosh (p.1/2)) (show 0≤2*z by positivity)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by simpa using A)) (cosh_pos p.2).le

theorem actual_center_of_mass(z:ℝ)(hz:0<z):
    (∫p:ℝ×ℝ,scalarPairDensity z p ∂cmMeasure)=scalarGraph z:=by
  rw [integral_prod _ (scalarPairDensity_L1 z hz)]
  unfold scalarGraph
  apply integral_congr_ae
  filter_upwards with θ
  change (∫η in Ioi (0:ℝ),spectralWeight θ*exp (-(2*z*cosh (θ/2))*cosh η))=_
  rw [integral_const_mul]
  unfold K0 Kmoment moment
  simp

theorem scaled_K0_log_limit(c:ℝ)(hc:0<c):
    Tendsto (fun s:ℝ=>K0 (c*exp (-s))/s) atTop (𝓝 1):=by
  have P:Tendsto (fun s:ℝ=>c*exp (-s)) atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun s=>show 0<c*exp (-s) by positivity⟩
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul c)
  have H:=actual_log_constant_limit.comp P
  have J:Tendsto (fun s:ℝ=>(K0 (c*exp (-s))+log (c*exp (-s))-log c)/s)
      atTop (𝓝 0):=(H.sub_const (log c)).div_atTop tendsto_id
  have A:=J.const_add 1
  rw [add_zero] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [log_mul hc.ne' (exp_pos _).ne',log_exp]
  field_simp [hs.ne']
  ring

#print axioms actual_center_of_mass
#print axioms scaled_K0_log_limit
end AdS5CFT4.Perturbative.O6Strong

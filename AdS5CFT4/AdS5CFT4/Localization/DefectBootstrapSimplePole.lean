import AdS5CFT4.Localization.DefectBootstrapThreshold
/-! The **simple** threshold pole of the actual second integrated
superblock. Its residue is the true finite integral of ₂F₁(2,3;6;x)
against (1-2x), obtained by Tannery and dominated convergence, rather
than estimating it using a fixed-x singular approximation. -/
noncomputable section
open Real Filter Set MeasureTheory Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

lemma coefficient_at_one(n:ℕ):ContinuousAt (fun a:ℝ=>hc a n) 1:=by
  unfold hc ordinaryHypergeometricCoefficient
  have A:Continuous (fun a:ℝ=>(ascPochhammer ℝ n).eval (a+1)):=
    (ascPochhammer ℝ n).continuous.comp (continuous_id.add continuous_const)
  have B:Continuous (fun a:ℝ=>(ascPochhammer ℝ n).eval (a+2)):=
    (ascPochhammer ℝ n).continuous.comp (continuous_id.add continuous_const)
  have C:Continuous (fun a:ℝ=>(ascPochhammer ℝ n).eval (2*a+4)):=
    (ascPochhammer ℝ n).continuous.comp ((continuous_id.const_mul 2).add continuous_const)
  have P:0<(ascPochhammer ℝ n).eval (2*(1:ℝ)+4):=ascPochhammer_pos _ _ (by norm_num)
  have D:ContinuousAt (fun a:ℝ=>((ascPochhammer ℝ n).eval (2*a+4))⁻¹) 1:=
    C.continuousAt.inv₀ P.ne'
  have F:Continuous (fun a:ℝ=>(n.factorial:ℝ)⁻¹*(ascPochhammer ℝ n).eval (a+1)*
      (ascPochhammer ℝ n).eval (a+2)):=(A.const_mul _).mul B
  exact F.continuousAt.mul D

lemma coefficient_limit(n:ℕ):Tendsto (fun a:ℝ=>hc a n) (𝓝[>] 1) (𝓝 (hc 1 n)):=
  (coefficient_at_one n).tendsto.mono_left nhdsWithin_le_nhds

lemma H_eq_tsum(a x:ℝ):H a x=∑'n,hc a n*x^n:=by
  unfold H hg
  simpa only [hc,smul_eq_mul] using ordinaryHypergeometric_sum_eq (a+1) (a+2) (2*a+4) x

lemma half_maj_summable:Summable (fun n:ℕ=>maj n*(1/2:ℝ)^n):=by
  have A:=hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) 2 (r:=1/2) (by norm_num)
  simpa [maj] using A.summable

lemma parameter_limit{x:ℝ}(X:0≤x)(Y:x≤1/2):
    Tendsto (fun a:ℝ=>H a x) (𝓝[>] 1) (𝓝 (H 1 x)):=by
  simp_rw [H_eq_tsum]
  apply tendsto_tsum_of_dominated_convergence half_maj_summable
    (fun n=>(coefficient_limit n).mul_const (x^n))
  filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with a A n
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (coeff_pos A.1 n).le (pow_nonneg X _))]
  exact mul_le_mul (coeff_maj A.1 A.2.le n) (pow_le_pow_left₀ X Y n)
    (pow_nonneg X _) (by unfold maj;positivity)

def simpleDensity(a x:ℝ):ℝ:=(1-2*x)*x^(a-1)*H a x
def simpleResidue:ℝ:=∫x,(1-2*x)*H 1 x ∂μ

lemma simple_density_at_one{x:ℝ}(X:0<x)(Y:x<1/2):
    Tendsto (fun a:ℝ=>simpleDensity a x) (𝓝[>] 1) (𝓝 ((1-2*x)*H 1 x)):=by
  have E:Continuous (fun a:ℝ=>x^(a-1)) :=
    (Real.continuous_const_rpow X.ne').comp (continuous_id.sub continuous_const)
  have T:Tendsto (fun a:ℝ=>x^(a-1)) (𝓝[>] 1) (𝓝 1):=by
    simpa using (E.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
  simpa [simpleDensity,mul_assoc] using
    ((T.mul (parameter_limit X.le Y.le)).const_mul (1-2*x))

lemma simple_density_measurable{a:ℝ}(A:1<a):Measurable (simpleDensity a):=by
  unfold simpleDensity
  exact ((by fun_prop : Measurable (fun x:ℝ=>1-2*x)).mul
    (Real.continuous_rpow_const (by linarith : 0≤a-1)).measurable).mul (H_measurable a)

lemma half_finite:μ univ<⊤:=by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  unfold half
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

local instance : IsFiniteMeasure μ:=⟨half_finite⟩

lemma simple_density_bound{a x:ℝ}(A:1<a)(B:a≤2)(X:0<x)(Y:x<1/2):
    ‖simpleDensity a x‖≤8:=by
  have W:0≤1-2*x:=by linarith
  have W1:1-2*x≤1:=by linarith
  have P:0≤x^(a-1):=Real.rpow_nonneg X.le _
  have P1:x^(a-1)≤1:=rpow_le_one X.le (by linarith) (by linarith)
  have H:=H_half_bounds A X.le Y.le
  have H1:DefectBootstrap.H a x≤8:=H.2.trans (H_half_uniform A B)
  unfold simpleDensity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg W P) (by linarith [H.1]))]
  exact (mul_le_mul (mul_le_mul W1 P1 P (by norm_num)) H1 (by linarith [H.1]) (by norm_num)).trans_eq (by ring)

lemma actual_simple_density{a:ℝ}(A:1<a):
    (a-1)*I2 a=∫x,simpleDensity a x ∂μ:=by
  rw [I2,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem half_measurable] with x X
  rw [K2_actual X.1,simpleDensity]
  field_simp [show a-1≠0 by linarith] <;>ring

theorem actual_simple_threshold:
    Tendsto (fun a:ℝ=>(a-1)*I2 a) (𝓝[>] 1) (𝓝 simpleResidue):=by
  have T:Tendsto (fun a:ℝ=>∫x,simpleDensity a x ∂μ) (𝓝[>] 1) (𝓝 simpleResidue):=by
    unfold simpleResidue
    apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (bound:=fun _=>8)
    · filter_upwards [self_mem_nhdsWithin] with a A
      exact (simple_density_measurable A).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with a A
      filter_upwards [ae_restrict_mem half_measurable] with x X
      exact simple_density_bound A.1 A.2.le X.1 X.2
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem half_measurable] with x X
      exact simple_density_at_one X.1 X.2
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with a A
  exact (actual_simple_density A).symm

#print axioms actual_simple_threshold
end AdS5CFT4.Localization.DefectBootstrap

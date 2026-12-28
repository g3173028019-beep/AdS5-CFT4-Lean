import AdS5CFT4.Localization.InternalCuspGlobalMetric
import AdS5CFT4.Localization.InternalCuspSechMoments
/-! Actual integrable signed-angle rate and vacuum-subtracted density
of the global static internal-cusp saddle for |ℓ| < 1. The physical
radial cutoff subtraction is the literal straight string 2sinh R. -/
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace AdS5CFT4.Localization.InternalCusp

def tArg(ℓ ρ:ℝ):ℝ:=ℓ^2*sechR ρ^2
def sArg(ℓ ρ:ℝ):ℝ:=sqrt (1-tArg ℓ ρ)
def invS(ℓ ρ:ℝ):ℝ:=1/sArg ℓ ρ
def angle(ℓ:ℝ):ℝ:=∫ρ,rate ℓ ρ
def reducedEnergy(ℓ:ℝ):ℝ:=∫ρ,renorm ρ (rate ℓ ρ)

lemma tArg_bound(ℓ ρ:ℝ):0 ≤ tArg ℓ ρ ∧ tArg ℓ ρ ≤ ℓ^2:=by
  unfold tArg
  have B:=pow_le_pow_left₀ (sech_pos ρ).le (sech_le_one ρ) 2
  constructor
  · positivity
  · simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left B (sq_nonneg ℓ)

lemma sArg_lower{ℓ:ℝ}(H:|ℓ| < 1)(ρ:ℝ):0 < sqrt (1-ℓ^2) ∧ sqrt (1-ℓ^2) ≤ sArg ℓ ρ:=by
  have B:=pow_lt_pow_left₀ H (abs_nonneg ℓ) (by norm_num : 2≠0)
  rw [sq_abs,one_pow] at B
  exact ⟨sqrt_pos.2 (sub_pos.mpr B),sqrt_le_sqrt (sub_le_sub_left (tArg_bound ℓ ρ).2 1)⟩

lemma sArg_sq{ℓ:ℝ}(H:|ℓ| < 1)(ρ:ℝ):sArg ℓ ρ^2=1-tArg ℓ ρ:=by
  unfold sArg
  have B:=pow_lt_pow_left₀ H (abs_nonneg ℓ) (by norm_num : 2≠0)
  rw [sq_abs,one_pow] at B
  apply sq_sqrt
  linarith [(tArg_bound ℓ ρ).2]

lemma rate_factor(ℓ ρ:ℝ)(H:|ℓ| < 1):rate ℓ ρ=ℓ*sechR ρ*invS ℓ ρ:=by
  have C:0 < cosh ρ:=cosh_pos ρ
  have A:0 < sArg ℓ ρ:=(sArg_lower H ρ).1.trans_le (sArg_lower H ρ).2
  have E:sqrt (cosh ρ^2-ℓ^2)=cosh ρ*sArg ℓ ρ:=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).1
    rw [sq_sqrt (rate_positive_den H ρ).le,mul_pow,sArg_sq H]
    unfold tArg sechR
    field_simp [C.ne']
  unfold rate invS sechR
  rw [E]
  ring

lemma actual_renorm_factor(ℓ ρ:ℝ)(H:|ℓ| < 1):
    renorm ρ (rate ℓ ρ)=cosh ρ*(invS ℓ ρ-1):=by
  have C:0 < cosh ρ:=cosh_pos ρ
  have A:0 < sArg ℓ ρ:=(sArg_lower H ρ).1.trans_le (sArg_lower H ρ).2
  have S:sqrt (cosh ρ^2-ℓ^2)=cosh ρ*sArg ℓ ρ:=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).1
    rw [sq_sqrt (rate_positive_den H ρ).le,mul_pow,sArg_sq H]
    unfold tArg sechR
    field_simp [C.ne']
  unfold renorm invS
  rw [density_eq,rate_sqrt ℓ ρ H,S]
  field_simp [C.ne',A.ne']
  <;>ring

lemma invS_sub(ℓ ρ:ℝ)(H:|ℓ| < 1):
    invS ℓ ρ-1=tArg ℓ ρ/(sArg ℓ ρ*(1+sArg ℓ ρ)):=by
  have A:0 < sArg ℓ ρ:=(sArg_lower H ρ).1.trans_le (sArg_lower H ρ).2
  have B:1+sArg ℓ ρ≠0:=by positivity
  unfold invS
  field_simp [A.ne',B]
  linarith only [sArg_sq H ρ]

lemma rate_cont{ℓ:ℝ}(H:|ℓ| < 1):Continuous (rate ℓ):=by
  unfold rate
  apply continuous_const.div (((continuous_cosh.pow 2).sub continuous_const).sqrt)
  intro ρ
  exact (sqrt_pos.2 (rate_positive_den H ρ)).ne'

lemma renorm_rate_cont{ℓ:ℝ}(H:|ℓ| < 1):
    Continuous (fun ρ=>renorm ρ (rate ℓ ρ)):=by
  have C:Continuous (fun ρ=>density ρ (rate ℓ ρ)):=by
    simp_rw [density_eq]
    exact continuous_cosh.mul ((continuous_const.add ((rate_cont H).pow 2)).sqrt)
  exact C.sub continuous_cosh

theorem actual_rate_L1{ℓ:ℝ}(H:|ℓ| < 1):Integrable (rate ℓ):=by
  let c:=sqrt (1-ℓ^2)
  have C:0 < c:=(sArg_lower H 0).1
  apply (sech_L1.const_mul (|ℓ|/c)).mono' (rate_cont H).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖rate ℓ x‖ ≤ (|ℓ|/c)*sechR x
  rw [Real.norm_eq_abs,rate_factor ℓ x H,abs_mul,abs_mul,abs_of_pos (sech_pos x)]
  have A:0 < sArg ℓ x:=C.trans_le (sArg_lower H x).2
  have B:0 < invS ℓ x:=div_pos one_pos A
  have L:invS ℓ x ≤ 1/c:=one_div_le_one_div_of_le C (sArg_lower H x).2
  rw [abs_of_pos B]
  have E:=mul_le_mul_of_nonneg_left L (mul_nonneg (abs_nonneg ℓ) (sech_pos x).le)
  convert E using 1 <;>ring

lemma renorm_density_bound{ℓ:ℝ}(H:|ℓ| < 1)(ρ:ℝ):
    0 ≤ renorm ρ (rate ℓ ρ) ∧ renorm ρ (rate ℓ ρ) ≤ (ℓ^2/sqrt (1-ℓ^2))*sechR ρ:=by
  let c:=sqrt (1-ℓ^2)
  let s:=sArg ℓ ρ
  have C:0 < c:=(sArg_lower H ρ).1
  have A:0 < s:=C.trans_le (sArg_lower H ρ).2
  have X:c ≤ s:=(sArg_lower H ρ).2
  have Y:c ≤ s*(1+s):=by nlinarith [sq_nonneg s]
  have E:renorm ρ (rate ℓ ρ)=ℓ^2*sechR ρ/(s*(1+s)):=by
    rw [actual_renorm_factor ℓ ρ H,invS_sub ℓ ρ H]
    change cosh ρ*(tArg ℓ ρ/(s*(1+s)))=ℓ^2*sechR ρ/(s*(1+s))
    unfold tArg sechR
    field_simp [(cosh_pos ρ).ne',A.ne',show 1+s≠0 by positivity]
    <;>ring
  rw [E]
  have N:0 ≤ ℓ^2*sechR ρ:=mul_nonneg (sq_nonneg _) (sech_pos _).le
  refine ⟨div_nonneg N (by positivity),?_⟩
  have L:=div_le_div_of_nonneg_left N C Y
  convert L using 1 <;>ring

theorem actual_renorm_L1{ℓ:ℝ}(H:|ℓ| < 1):Integrable (fun ρ=>renorm ρ (rate ℓ ρ)):=by
  apply (sech_L1.const_mul (ℓ^2/sqrt (1-ℓ^2))).mono' (renorm_rate_cont H).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_of_nonneg (renorm_density_bound H x).1]
    exact (renorm_density_bound H x).2)

theorem vacuum_cutoff(R:ℝ):(∫ρ in -R..R,cosh ρ)=2*sinh R:=by
  rw [integral_eq_sub_of_hasDerivAt (fun ρ _=>hasDerivAt_sinh ρ) (continuous_cosh.intervalIntegrable _ _),sinh_neg]
  ring

theorem actual_finite_cutoff(ℓ R:ℝ)(H:|ℓ| < 1):
    (∫ρ in -R..R,density ρ (rate ℓ ρ))-2*sinh R =
      ∫ρ in -R..R,renorm ρ (rate ℓ ρ):=by
  rw [←vacuum_cutoff R]
  unfold renorm
  have C:Continuous (fun ρ=>density ρ (rate ℓ ρ)):=by
    simp_rw [density_eq]
    exact continuous_cosh.mul ((continuous_const.add ((rate_cont H).pow 2)).sqrt)
  rw [intervalIntegral.integral_sub (C.intervalIntegrable _ _) (continuous_cosh.intervalIntegrable _ _)]

#print axioms actual_rate_L1
#print axioms actual_renorm_L1
#print axioms actual_finite_cutoff
end AdS5CFT4.Localization.InternalCusp

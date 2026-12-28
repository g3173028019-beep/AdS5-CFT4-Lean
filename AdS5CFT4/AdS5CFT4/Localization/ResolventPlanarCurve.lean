import AdS5CFT4.Localization.ResolventComplexCovariance
import AdS5CFT4.Localization.ResolventBoundedContinuity
/-! # Actual semicircle resolvent spectral curve
The exact finite-rank complex loop equation and true bounded-test
covariance are combined with actual weak convergence of the
original finite-rank measured eigenvalues. The limiting complex
function is its literal semicircle Stieltjes transform, not chosen
as a solution of a formal quadratic equation. -/
open Complex Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Resolvent
open Bounded JointHermite

def limitR(z:ℂ):ℂ:=(semicircle (rr z):ℂ)+Complex.I*(semicircle (ri z):ℂ)

theorem empirical_read{N:ℕ}(z:ℂ):
    read (empirical (N:=N) z)=read (scaledTrace (N:=N) z)/(N:ℂ):=by
  change read (fun x:cartan N↦scaledTrace z x/(N:ℂ))=_
  simp_rw [div_eq_mul_inv,show ∀x:cartan N,scaledTrace z x*(N:ℂ)⁻¹=(N:ℂ)⁻¹*scaledTrace z x by intro;ring]
  rw [read_mul_const]
  ring

theorem empirical_re(n:ℕ){z:ℂ}(H:z.im≠0):
    (read (empirical (N:=n+2) z)).re=scaledMean (n+2) (rr z):=by
  have E:((n+2:ℕ):ℂ)=(((n+2:ℕ):ℝ):ℂ):=by norm_cast
  rw [empirical_read,E,Complex.div_ofReal_re,mean_re n H,actual_one n _ (fr_meas _ H) (by positivity) (fr_bound _ H)]
  rfl

theorem empirical_im(n:ℕ){z:ℂ}(H:z.im≠0):
    (read (empirical (N:=n+2) z)).im=scaledMean (n+2) (ri z):=by
  have E:((n+2:ℕ):ℂ)=(((n+2:ℕ):ℝ):ℂ):=by norm_cast
  rw [empirical_read,E,Complex.div_ofReal_im,mean_im n H,actual_one n _ (fi_meas _ H) (by positivity) (fi_bound _ H)]
  rfl

theorem actual_mean_limit{z:ℂ}(H:z.im≠0):
    Tendsto (fun n:ℕ↦read (empirical (N:=n+2) z)) atTop (𝓝 (limitR z)):=by
  have L:=scaled_continuous_limit (rr z) (rr_cont H) (by positivity) (rr_bound H)
  have M:=scaled_continuous_limit (ri z) (ri_cont H) (by positivity) (ri_bound H)
  have A:=Complex.continuous_ofReal.continuousAt.tendsto.comp L
  have B:=Complex.continuous_ofReal.continuousAt.tendsto.comp M
  have S:=A.add (B.const_mul Complex.I)
  unfold limitR
  apply S.congr
  intro n
  change (scaledMean (n+2) (rr z):ℂ)+Complex.I*(scaledMean (n+2) (ri z):ℂ)=read (empirical (N:=n+2) z)
  rw [←empirical_re n H,←empirical_im n H,mul_comm Complex.I]
  exact Complex.re_add_im _

theorem actual_cov_limit{z:ℂ}(H:z.im≠0):Tendsto (fun n:ℕ↦normalizedCov n z) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have I:Tendsto (fun n:ℕ↦(n+2:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have A:=I.const_mul (8*(|z.im|⁻¹)^2)
  simp only [mul_zero] at A
  apply squeeze_zero' (Eventually.of_forall (fun n↦norm_nonneg _)) _ A
  exact Eventually.of_forall (fun n↦(normalized_cov_bound n H).trans_eq (by ring))

theorem actual_curve{z:ℂ}(H:z.im≠0):limitR z^2-z*limitR z+1=0:=by
  have A:=actual_mean_limit H
  have B:=((A.const_mul z).sub_const 1).sub (A.pow 2)
  have C:Tendsto (fun n:ℕ↦z*read (empirical (N:=n+2) z)-1-(read (empirical (N:=n+2) z))^2)
      atTop (𝓝 0):=by
    apply (actual_cov_limit H).congr
    intro n
    unfold normalizedCov
    rw [scaled_finite_loop (N:=n+2) (by omega) H]
  have E:=tendsto_nhds_unique B C
  linear_combination -E

/-- The actual limiting transform on the upper half-plane has
strictly negative imaginary part; this chooses the physical branch. -/
theorem limit_im_negative{z:ℂ}(H:0<z.im):(limitR z).im<0:=by
  unfold limitR
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,one_mul,zero_mul,zero_add,add_zero]
  have A:∀x∈Set.Icc (-2:ℝ) 2,ri z x≤ -z.im/(‖z‖+2)^2:=by
    intro x X
    have B:‖z-(x:ℂ)‖≤‖z‖+2:=by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_real,Real.norm_eq_abs]
      gcongr
      exact abs_le.mpr ⟨X.1,X.2⟩
    have D0:0<‖z-(x:ℂ)‖:=norm_pos_iff.mpr (denom_ne H.ne' x)
    have U:0<(‖z‖+2)^2:=by positivity
    unfold ri R
    rw [Complex.inv_im,Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.normSq_eq_norm_sq]
    apply (div_le_div_iff₀ (sq_pos_of_pos D0) U).2
    have C:=pow_le_pow_left₀ (norm_nonneg _) B 2
    nlinarith only [mul_le_mul_of_nonneg_left C H.le]
  have B:semicircle (ri z)≤ -z.im/(‖z‖+2)^2:=by
    unfold semicircle
    have L:Continuous (fun x:ℝ↦Real.sqrt (4-x^2)):=by fun_prop
    have C:=intervalIntegral.integral_mono_on (μ:=volume) (by norm_num:(-2:ℝ)≤2)
      ((L.mul (ri_cont H.ne')).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x X↦mul_le_mul_of_nonneg_left (A x X) (sqrt_nonneg (4-x^2)))
    apply (mul_le_mul_of_nonneg_left C (by positivity:0≤1/(2*π))).trans_eq
    simp_rw [show ∀x:ℝ,Real.sqrt (4-x^2)*(-z.im/(‖z‖+2)^2)=(-z.im/(‖z‖+2)^2)*Real.sqrt (4-x^2) by intro;ring,intervalIntegral.integral_const_mul]
    have M:(1/(2*π))*(∫x in (-2:ℝ)..2,Real.sqrt (4-x^2))=1:=by simpa [semicircle] using semicircle_mass
    linarith only [congrArg (fun t:ℝ↦(-z.im/(‖z‖+2)^2)*t) M]
  exact B.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos H) (by positivity))

theorem physical_branch_unique{z w:ℂ}(H:0<z.im)(Q:w^2-z*w+1=0)(W:w.im<0):
    w=limitR z:=by
  by_contra E
  have R:=actual_curve H.ne'
  have D:(w-limitR z)*(w+limitR z-z)=0:=by linear_combination Q-R
  have A:w+limitR z-z=0:=(mul_eq_zero.mp D).resolve_left (sub_ne_zero.mpr E)
  have B:=congrArg Complex.im A
  simp only [Complex.sub_im,Complex.add_im,Complex.zero_im] at B
  linarith [limit_im_negative H]

#print axioms actual_mean_limit
#print axioms actual_curve
#print axioms physical_branch_unique
end AdS5CFT4.Localization.Resolvent

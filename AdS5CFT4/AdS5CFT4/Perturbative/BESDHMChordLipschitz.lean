import AdS5CFT4.Perturbative.BESDHMExteriorSeries

/-! Actual log-Gamma heat kernel chord-Lipschitz bound for the first
unit-circle crossing at finite real g (Arutyunov–Frolov 0904.4575v3 §3).
Derive a dominated difference from the literal subtracted thermal
density rather than treating a continuous kernel as Cauchy-smooth. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter

theorem regDensity_jet(a:ℝ){t:ℝ}(T:0<t):
    HasDerivAt (fun b=>regDensity b t) ((1-cos (a*t))/(exp t-1)) a:=by
  have N:exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'
  unfold regDensity
  convert (((hasDerivAt_id a).mul_const t).sub (((hasDerivAt_id a).mul_const t).sin)).div_const
    (t*(exp t-1)) using 1
  · funext x
    simp [id_eq,mul_comm]
  · field_simp [T.ne',N]
    <;>simp [id_eq,mul_comm]

theorem regDensity_der_bound(a M:ℝ)(A:|a|≤M){t:ℝ}(T:0<t):
    ‖deriv (fun b=>regDensity b t) a‖≤M^2/2*boseMoment 2 t:=by
  rw [(regDensity_jet a T).deriv,Real.norm_eq_abs,abs_of_nonneg (div_nonneg
      (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (one_le_exp_iff.mpr T.le)))]
  have L:1-cos (a*t)≤(a*t)^2/2:=by linarith [Real.one_sub_sq_div_two_le_cos (x:=a*t)]
  have Q:a^2≤M^2:=by
    have H:=sq_le_sq.mpr (A.trans (le_abs_self M))
    exact H
  unfold boseMoment
  calc
    _≤((a*t)^2/2)/(exp t-1):=div_le_div_of_nonneg_right L (sub_nonneg.mpr (one_le_exp_iff.mpr T.le))
    _=a^2/2*(t^2/(exp t-1)):=by ring
    _≤_:=mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_exp_iff.mpr T.le)))

theorem regDensity_lipschitz(a b M:ℝ)(A:|a|≤M)(B:|b|≤M){t:ℝ}(T:0<t):
    ‖regDensity a t-regDensity b t‖≤(M^2/2*boseMoment 2 t)*|a-b|:=by
  have H:∀v∈Icc (-M) M,DifferentiableAt ℝ (fun b=>regDensity b t) v:=
    fun v _=>(regDensity_jet v T).differentiableAt
  have R:∀v∈Icc (-M) M,‖deriv (fun b=>regDensity b t) v‖≤M^2/2*boseMoment 2 t:=
    fun v V=>regDensity_der_bound v M (abs_le.mpr V) T
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le H R (abs_le.mp B) (abs_le.mp A)

def phaseLip(ℓ M:ℝ):ℝ:=|ℓ|+2*M^2*zeta 3
theorem phaseLip_nonneg(ℓ M:ℝ):0≤phaseLip ℓ M:=by
  unfold phaseLip
  positivity [(zetaPos (by decide:1<3)).le]

theorem gammaPhase_lipschitz(ℓ a b M:ℝ)(A:|a|≤M)(B:|b|≤M):
    |gammaPhase ℓ a-gammaPhase ℓ b|≤phaseLip ℓ M*|a-b|:=by
  have E:∀ᵐ t ∂timeMeasure,‖regDensity a t-regDensity b t‖≤
      (M^2/2*|a-b|)*boseMoment 2 t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    convert regDensity_lipschitz a b M A B T using 1 <;> ring
  have D:=norm_integral_le_of_norm_le ((bose_L1 2 (by decide)).const_mul (M^2/2*|a-b|)) E
  change ‖∫t,regDensity a t-regDensity b t ∂timeMeasure‖≤(∫t,(M^2/2*|a-b|)*boseMoment 2 t ∂timeMeasure) at D
  have BE:(∫t,boseMoment 2 t ∂timeMeasure)=2*zeta 3:=by
    simpa [timeMeasure] using (bose_eval 2 (by decide))
  rw [integral_const_mul,BE,integral_sub (regDensity_L1 a) (regDensity_L1 b),Real.norm_eq_abs] at D
  norm_num at D
  unfold gammaPhase phaseLip
  calc
    _=|ℓ*(a-b)+2*((∫t,regDensity a t ∂timeMeasure)-(∫t,regDensity b t ∂timeMeasure))|:=by ring_nf
    _≤|ℓ*(a-b)|+|2*((∫t,regDensity a t ∂timeMeasure)-(∫t,regDensity b t ∂timeMeasure))|:=abs_add_le _ _
    _≤_:=by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
      linarith [D]

theorem circular_re(θ:ℝ):(circular 1 θ).re=cos θ:=by
  simp [circular,Complex.exp_mul_I,←Complex.ofReal_cos]

def chordLip(g ℓ:ℝ):ℝ:=phaseLip ℓ (4*|g|)*(2*|g|)
theorem chordLip_nonneg(g ℓ:ℝ):0≤chordLip g ℓ:=mul_nonneg (phaseLip_nonneg _ _) (by positivity)

theorem actual_gamma_chord(g ℓ θ ψ φ:ℝ):
    ‖(gammaKernel g ℓ (θ,φ):ℂ)-(gammaKernel g ℓ (ψ,φ):ℂ)‖≤
      chordLip g ℓ*‖circular 1 θ-circular 1 ψ‖:=by
  rw [←Complex.ofReal_sub,Complex.norm_real]
  have D:=gammaPhase_lipschitz ℓ (argument g (θ,φ)) (argument g (ψ,φ)) (4*|g|)
    (argument_bound g _) (argument_bound g _)
  apply D.trans
  unfold chordLip
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (phaseLip_nonneg _ _)
  unfold argument
  simp only [Prod.fst,Prod.snd]
  rw [show 2*g*(cos θ-cos φ)-2*g*(cos ψ-cos φ)=2*g*(cos θ-cos ψ) by ring,abs_mul,abs_mul,
    abs_of_pos (by norm_num:(0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have E:=Complex.abs_re_le_norm (circular 1 θ-circular 1 ψ)
  simpa [Complex.sub_re,circular_re] using E

#print axioms gammaPhase_lipschitz
#print axioms actual_gamma_chord
end AdS5CFT4.Perturbative.BES

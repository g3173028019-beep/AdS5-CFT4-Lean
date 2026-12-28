import AdS5CFT4.Localization.WallHiggsGreen
import AdS5CFT4.Localization.BoundaryMatterFourier
/-! Actual Cartan measure for SQED Higgs topological insertions.
The real FI source is denoted η and the 1d length normalization ℓ;
Dedushenko–Pufu–Yacoby arXiv:1610.00740 Eq.(7.1),(8.1).
The source-dependent integral is evaluated by the previously
proved true Fourier-Beta transform, not a formal gamma density. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.WallHiggs
open BoundaryMatter AdS4CFT3.Oscillatory
def weight(n:ℕ)(η σ:ℝ):ℂ:=(h σ:ℂ)^n*char η (2*π*σ)
theorem weight_L1{n:ℕ}(N:0<n)(η:ℝ):Integrable (weight n η):=by
  apply (hyper_L1 N).mono'
  · exact (show Continuous (weight n η) by unfold weight h char;fun_prop (disch:=intro;positivity)).aestronglyMeasurable
  · filter_upwards with σ
    rw [weight,norm_mul,char_norm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h_pos σ)]
    exact le_refl _
theorem measured_partition{n:ℕ}(N:0<n)(η:ℝ): (∫σ,weight n η σ)=(gammaWeight n η:ℂ):=by
  simpa only [weight,h,hyperWeight,Complex.ofReal_pow] using actual_transform N η

theorem freqStep(n:ℕ)(η:ℝ):freq (n+2) η=freq n η+1:=by unfold freq;push_cast;ring
theorem freqNorm(n:ℕ)(η:ℝ):‖freq n η‖^2=(n:ℝ)^2/4+η^2:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [freq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring
theorem gammaStep{n:ℕ}(N:0<n)(η:ℝ):gammaWeight (n+2) η=
    (((n:ℝ)^2/4+η^2)/(n*(n+1)))*gammaWeight n η:=by
  have H:(0:ℝ)<n:=by exact_mod_cast N
  have C:freq n η≠0:=by
    intro E;have K:=freq_pos N η;rw [E,Complex.zero_re] at K;exact lt_irrefl _ K
  have G:Real.Gamma ((n:ℝ)+2)=(n+1)*n*Real.Gamma n:=by
    rw [show (n:ℝ)+2=((n:ℝ)+1)+1 by ring,Real.Gamma_add_one (by positivity : (n:ℝ)+1≠0),Real.Gamma_add_one H.ne']
    ring
  unfold gammaWeight
  rw [freqStep,Complex.Gamma_add_one _ C,norm_mul,mul_pow,freqNorm]
  push_cast
  rw [G]
  field_simp [H.ne',show (n:ℝ)+1≠0 by positivity,(Real.Gamma_pos_of_pos H).ne',pi_ne_zero]
  <;>ring

def ratio(n:ℕ)(η:ℝ):ℕ→ℝ
  | 0=>1
  | p+1=>ratio n η p * ((((n+2*p:ℕ):ℝ)^2/4+η^2)/(((n+2*p:ℕ):ℝ)*(((n+2*p:ℕ):ℝ)+1)))
theorem measured_ratio{n:ℕ}(N:0<n)(η:ℝ)(p:ℕ):
    gammaWeight (n+2*p) η=ratio n η p *gammaWeight n η:=by
  induction p with
  | zero=>simp [ratio]
  | succ p IH=>
    rw [show n+2*(p+1)=n+2*p+2 by omega,gammaStep (by omega),IH,ratio]
    ring
theorem ratio_one(η:ℝ):ratio 2 η 1=(1+η^2)/6:=by norm_num [ratio] <;> ring
theorem ratio_two(η:ℝ):ratio 2 η 2=(1+η^2)*(4+η^2)/120:=by norm_num [ratio] <;> ring

#print axioms weight_L1
#print axioms measured_partition
#print axioms measured_ratio
end AdS5CFT4.Localization.WallHiggs

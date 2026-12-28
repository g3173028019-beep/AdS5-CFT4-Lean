import AdS5CFT4.Perturbative.XXXHalfFilledSech
import AdS5CFT4.Perturbative.XXXHalfFilledCauchy
import Mathlib.Analysis.Fourier.Convolution
/-! # Actual half-filled Lieb integral equation, not a selected ansatz.
The physical thermodynamic input is the no-hole real-root equation
ρ + a₂⋆ρ = a₁, aₙ(u)=n/[2π(u²+(n/2)²)] from differentiating the
one-loop SU(2) Bethe equations. The passage from every finite discrete
root configuration to this equation is not assumed to be proved.
The genuine Cauchy/sech transforms prove existence and uniqueness
in continuous integrable functions, with a real positive half filling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.HalfFilled
open Real Complex Set MeasureTheory Filter ContinuousLinearMap
open scoped FourierTransform Topology Convolution
open AdS4CFT3.MellinContactDoubleFourier
set_option backward.isDefEq.respectTransparency false
def conv (a:ℝ) (f:ℝ→ℂ):ℝ→ℂ:=cauchy a ⋆[ContinuousLinearMap.mul ℂ ℂ] f
theorem conv_read (a:ℝ) (f:ℝ→ℂ) (x:ℝ):conv a f x=∫t:ℝ,cauchy a t*f (x-t):=rfl
theorem conv_L1 {a:ℝ} (A:0<a) {f:ℝ→ℂ} (F:Integrable f):Integrable (conv a f):=
  (cauchy_L1 A).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) F
theorem cauchy_bounded {a:ℝ} (A:0<a):BddAbove (Set.range (fun x=>‖cauchy a x‖)):=by
  use 1/(π*a)
  intro y Y
  obtain ⟨x,rfl⟩:=Y
  change ‖cauchy a x‖≤1/(π*a)
  unfold cauchy
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have P:0<π*a:=by positivity
  have Q:0<π*(a^2+x^2):=by positivity
  apply (div_le_div_iff₀ Q P).mpr
  nlinarith [mul_nonneg pi_pos.le (sq_nonneg x)]
theorem conv_cont {a:ℝ} (A:0<a) {f:ℝ→ℂ} (F:Integrable f):Continuous (conv a f):=
  (cauchy_bounded A).continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℂ ℂ) (cauchy_cont A) F
theorem conv_transform {a:ℝ} (A:0<a) {f:ℝ→ℂ} (F:Integrable f) (ξ:ℝ):
    𝓕 (conv a f) ξ=decay a ξ*(𝓕 f ξ):=by
  unfold conv
  rw [Real.fourier_mul_convolution_eq (cauchy_L1 A) F,cauchy_fourier A]
theorem phase_norm (x ξ:ℝ):‖phase x ξ‖=1:=by unfold phase;rw [Complex.norm_exp_ofReal_mul_I]
theorem phase_L1 {f:ℝ→ℂ} (F:Integrable f) (ξ:ℝ):Integrable (fun x=>phase x ξ*f x):=by
  have C:Continuous (fun x:ℝ=>phase x ξ):=by unfold phase;fun_prop
  apply F.norm.mono' (C.aestronglyMeasurable.mul F.aestronglyMeasurable)
  apply ae_of_all;intro x
  change ‖phase x ξ*f x‖≤‖f x‖
  rw [norm_mul,phase_norm,one_mul]
theorem transform_add {f g:ℝ→ℂ} (F:Integrable f) (G:Integrable g) (ξ:ℝ):
    𝓕 (f+g) ξ=𝓕 f ξ+𝓕 g ξ:=by
  rw [formula,formula,formula]
  simp_rw [Pi.add_apply,mul_add]
  exact integral_add (phase_L1 F ξ) (phase_L1 G ξ)
def lieb (f:ℝ→ℂ):ℝ→ℂ:=f+conv 1 f
theorem lieb_L1 {f:ℝ→ℂ} (F:Integrable f):Integrable (lieb f):=F.add (conv_L1 (by norm_num) F)
theorem lieb_cont {f:ℝ→ℂ} (F:Continuous f) (I:Integrable f):Continuous (lieb f):=F.add (conv_cont (by norm_num) I)
theorem spectral_relation (ξ:ℝ):(1+decay 1 ξ)*rootDensity ξ=decay (1/2) ξ:=by
  have C:Real.cosh (π*ξ)=Real.cosh (π*|ξ|):=by
    rw [←Real.cosh_abs (π*ξ),abs_mul,abs_of_pos pi_pos]
  let t:=π*|ξ|
  have E:(1+Real.exp (-2*t))/(2*Real.cosh t)=Real.exp (-t):=by
    have P:0<Real.exp t:=Real.exp_pos _
    have M:0<Real.exp t+(Real.exp t)⁻¹:=by positivity
    have W:Real.exp (-2*t)=((Real.exp t)^2)⁻¹:=by
      rw [show -2*t= -(t+t) by ring,Real.exp_neg,Real.exp_add,pow_two]
    rw [W,Real.cosh_eq,Real.exp_neg]
    field_simp [P.ne',M.ne'] <;>ring
  unfold decay rootDensity
  rw [C]
  have R:(1+Real.exp (-2*π*1*|ξ|))*(1/(2*Real.cosh (π*|ξ|)))=Real.exp (-2*π*(1/2)*|ξ|):=by
    rw [show -2*π*1*|ξ|= -2*t by unfold t;ring,show -2*π*(1/2)*|ξ|= -t by unfold t;ring]
    change (1+Real.exp (-2*t))*(1/(2*Real.cosh t))=Real.exp (-t)
    rw [mul_one_div];exact E
  exact_mod_cast R
theorem lieb_transform {f:ℝ→ℂ} (F:Integrable f) (ξ:ℝ):
    𝓕 (lieb f) ξ=(1+decay 1 ξ)*(𝓕 f ξ):=by
  unfold lieb
  rw [transform_add F (conv_L1 (by norm_num) F),conv_transform (by norm_num) F]
  ring
theorem root_solves:lieb rootDensity=cauchy (1/2):=by
  have E:𝓕 (lieb rootDensity)=𝓕 (cauchy (1/2)):=by
    funext ξ
    rw [lieb_transform root_L1,root_fourier,cauchy_fourier (by norm_num)]
    exact spectral_relation ξ
  have I:Integrable (𝓕 (cauchy (1/2))) :=by
    rw [show 𝓕 (cauchy (1/2))=decay (1/2) from funext (cauchy_fourier (by norm_num))]
    exact decay_L1 (by norm_num)
  have A:𝓕⁻ (𝓕 (lieb rootDensity))=lieb rootDensity:=(lieb_cont root_cont root_L1).fourierInv_fourier_eq (lieb_L1 root_L1) (E.symm ▸ I)
  have B:𝓕⁻ (𝓕 (cauchy (1/2)))=cauchy (1/2):=(cauchy_cont (by norm_num)).fourierInv_fourier_eq (cauchy_L1 (by norm_num)) I
  rw [E] at A
  exact A.symm.trans B
theorem root_unique {f:ℝ→ℂ} (F:Continuous f) (I:Integrable f) (H:lieb f=cauchy (1/2)):
    f=rootDensity:=by
  have E:𝓕 f=𝓕 rootDensity:=by
    funext ξ
    have A:=lieb_transform I ξ
    rw [H,cauchy_fourier (by norm_num)] at A
    rw [root_fourier]
    have P:1+decay 1 ξ≠0:=by
      unfold decay
      exact_mod_cast (show 1+Real.exp (-2*π*1*|ξ|)≠0 by positivity)
    exact mul_left_cancel₀ P (A.symm.trans (spectral_relation ξ).symm)
  have R:Integrable (𝓕 rootDensity):=by rw [funext root_fourier];exact root_L1
  have B:=root_cont.fourierInv_fourier_eq root_L1 R
  have A:=F.fourierInv_fourier_eq I (E.symm ▸ R)
  rw [E] at A
  exact A.symm.trans B
end AdS5CFT4.Perturbative.XXX.HalfFilled
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.root_solves
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.root_unique

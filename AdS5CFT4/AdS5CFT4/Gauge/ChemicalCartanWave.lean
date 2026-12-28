import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! Selected quantized free SU(2) relative Cartan zero-mode plane
in a flat finite-volume regulator. The residual Weyl action is
X→−X. Genuine even integer angular-momentum test waves, not
classical continuous charge. This does not construct the full
interacting SYM quantum Hilbert space. -/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalCartan
open Real Complex Set MeasureTheory Filter
open scoped Interval Topology

def bump(t:ℝ):ℝ:=(t-1)^2*(2-t)^2
def bumpD(t:ℝ):ℝ:=2*(t-1)*(2-t)^2-2*(t-1)^2*(2-t)
theorem actual_bump_jet(t:ℝ):HasDerivAt bump (bumpD t) t:=by
  have J:=(((hasDerivAt_id' t).sub_const 1).pow 2).mul (((hasDerivAt_id' t).const_sub 2).pow 2)
  apply J.congr_deriv
  unfold bumpD
  norm_num <;>ring
theorem compact_endpoint_jets:
    bump 1=0 ∧ bump 2=0 ∧ bumpD 1=0 ∧ bumpD 2=0:=by norm_num [bump,bumpD]
def polar(r θ:ℝ):ℝ×ℝ:=(r*Real.cos θ,r*Real.sin θ)
def radTangent(θ:ℝ):ℝ×ℝ:=(Real.cos θ,Real.sin θ)
def angTangent(r θ:ℝ):ℝ×ℝ:=(-r*Real.sin θ,r*Real.cos θ)
def dot(a b:ℝ×ℝ):ℝ:=a.1*b.1+a.2*b.2
theorem actual_polar_gram(r θ:ℝ):
    dot (radTangent θ) (radTangent θ)=1 ∧
    dot (radTangent θ) (angTangent r θ)=0 ∧
    dot (angTangent r θ) (angTangent r θ)=r^2:=by
  unfold dot radTangent angTangent
  refine ⟨?_,by ring,?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · nlinarith [congrArg (fun z:ℝ=>r^2*z) (Real.sin_sq_add_cos_sq θ)]
theorem actual_polar_jets(r θ:ℝ):
    HasDerivAt (fun r=>(polar r θ).1) (radTangent θ).1 r ∧
    HasDerivAt (fun r=>(polar r θ).2) (radTangent θ).2 r ∧
    HasDerivAt (fun θ=>(polar r θ).1) (angTangent r θ).1 θ ∧
    HasDerivAt (fun θ=>(polar r θ).2) (angTangent r θ).2 θ:=by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [polar,radTangent] using (hasDerivAt_id' r).mul_const (Real.cos θ)
  · simpa [polar,radTangent] using (hasDerivAt_id' r).mul_const (Real.sin θ)
  · simpa [polar,angTangent,neg_mul,mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  · exact (Real.hasDerivAt_sin θ).const_mul r
def phase(n:ℤ)(θ:ℝ):ℂ:=Complex.exp (I*(n:ℂ)*(θ:ℂ))
theorem phase_norm(n:ℤ)(θ:ℝ):‖phase n θ‖=1:=by
  unfold phase
  rw [Complex.norm_exp]
  simp [mul_re,mul_im]
theorem phase_jet(n:ℤ)(θ:ℝ):HasDerivAt (phase n) (I*(n:ℂ)*phase n θ) θ:=by
  have H:=((hasDerivAt_id' θ).ofReal_comp.const_mul (I*(n:ℂ))).cexp
  apply H.congr_deriv
  simp [phase,mul_comm]
theorem phase_Weyl(n:ℤ)(θ:ℝ):phase (2*n) (θ+π)=phase (2*n) θ:=by
  unfold phase
  push_cast
  have H:I*(2*(n:ℂ))*((θ:ℂ)+(π:ℂ))=
      I*(2*(n:ℂ))*(θ:ℂ)+(n:ℂ)*(2*(π:ℂ)*I):=by ring
  rw [H,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

def normMoment:ℝ:=∫t in (1:ℝ)..2,t*bump t^2
def radialMoment:ℝ:=∫t in (1:ℝ)..2,t*bumpD t^2
def angMoment:ℝ:=∫t in (1:ℝ)..2,bump t^2/t
theorem actual_norm_pos:0<normMoment:=by
  have C:Continuous (fun t:ℝ=>t*bump t^2):=by unfold bump;fun_prop
  have I:IntegrableOn (fun t:ℝ=>t*bump t^2) (Ioo 1 2):=(C.intervalIntegrable 1 2).1.mono_set Ioo_subset_Ioc_self
  have P(t:ℝ)(ht:t∈Ioo (1:ℝ) 2):0<t*bump t^2:=by
    have A:0<t-1:=sub_pos.mpr ht.1
    have B:0<2-t:=sub_pos.mpr ht.2
    have tp:0<t:=by linarith [ht.1]
    unfold bump
    positivity
  unfold normMoment
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
  apply (integral_pos_iff_support_of_nonneg_ae _ I).mpr
  · have H:Ioo (1:ℝ) 2⊆Function.support (fun t=>t*bump t^2):=fun t ht=>(P t ht).ne'
    have V:0<volume.restrict (Ioo (1:ℝ) 2) (Ioo 1 2):=by rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo];norm_num
    exact V.trans_le (measure_mono H)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (P t ht).le
theorem measured_moments_nonneg:0≤radialMoment ∧ 0≤angMoment:=by
  unfold radialMoment angMoment
  constructor <;>apply intervalIntegral.integral_nonneg (by norm_num)
  all_goals
    intro t ht
    have H:0<t:=by linarith [ht.1]
    positivity

def radialAmp(R r:ℝ):ℝ:=bump (r/R)/(R*sqrt normMoment)
def radialAmpD(R r:ℝ):ℝ:=bumpD (r/R)/(R^2*sqrt normMoment)
def wave(R:ℝ)(n:ℤ)(r θ:ℝ):ℂ:=(radialAmp R r:ℂ)*phase n θ
def waveR(R:ℝ)(n:ℤ)(r θ:ℝ):ℂ:=(radialAmpD R r:ℂ)*phase n θ
def waveθ(R:ℝ)(n:ℤ)(r θ:ℝ):ℂ:=I*(n:ℂ)*wave R n r θ
theorem actual_wave_jets {R:ℝ}(hR:0<R)(n:ℤ)(r θ:ℝ):
    HasDerivAt (fun r=>wave R n r θ) (waveR R n r θ) r ∧
    HasDerivAt (wave R n r) (waveθ R n r θ) θ:=by
  have J:=((actual_bump_jet (r/R)).comp r ((hasDerivAt_id' r).div_const R)).div_const (R*sqrt normMoment)
  have D:HasDerivAt (radialAmp R) (radialAmpD R r) r:=by
    apply J.congr_deriv
    unfold radialAmpD
    field_simp [hR.ne',(sqrt_pos.mpr actual_norm_pos).ne'] <;>ring
  constructor
  · exact (D.ofReal_comp).mul_const (phase n θ)
  · apply ((phase_jet n θ).const_mul (radialAmp R r:ℂ)).congr_deriv
    unfold waveθ wave
    ring
theorem actual_Weyl_trial(R:ℝ)(n:ℤ)(r θ:ℝ):wave R (2*n) r (θ+π)=wave R (2*n) r θ:=by
  unfold wave
  rw [phase_Weyl]
#print axioms actual_polar_gram
#print axioms actual_polar_jets
#print axioms phase_Weyl
#print axioms actual_norm_pos
#print axioms actual_wave_jets
#print axioms actual_Weyl_trial
end AdS5CFT4.Gauge.ChemicalCartan

import AdS5CFT4.Perturbative.InclusiveBPSGammaLimits
import AdS5CFT4.Perturbative.InclusiveBPSRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! # Independent finite parts of real and virtual inclusive channels

The timelike cosine must be kept before taking the physical finite
part. It shifts the virtual constant by -π²/2 in the normalized
Gamma factor's quadratic jet. The two real punctured limits agree
only after this continuation, not just from pole cancellation.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InclusiveBPS
open Real Set Filter
open scoped Topology

def realLog (a : ℝ) := 2*logReg a-logReg (3*a)
def virtLog (a : ℝ) := logReg (-a)+2*logReg a-logReg (2*a)

theorem real_log_eq {a : ℝ} (h : |a|<1/4) : log (realNorm a)=realLog a := by
  have H := abs_lt.mp h
  have A : 0<Gamma (1+a) := Gamma_pos_of_pos (by linarith)
  have B : 0<Gamma (1+3*a) := Gamma_pos_of_pos (by linarith)
  unfold realNorm realLog logReg
  rw [log_div (by positivity) B.ne',log_mul (exp_pos _).ne' (pow_ne_zero 2 A.ne'),
    log_exp,log_pow]
  ring

theorem virt_log_eq {a : ℝ} (h : |a|<1/4) : log (virtNorm a)=virtLog a := by
  have H := abs_lt.mp h
  have A : 0<Gamma (1+a) := Gamma_pos_of_pos (by linarith)
  have B : 0<Gamma (1-a) := Gamma_pos_of_pos (by linarith)
  have C : 0<Gamma (1+2*a) := Gamma_pos_of_pos (by linarith)
  unfold virtNorm virtLog logReg
  rw [log_div (by positivity) C.ne',log_mul (by positivity) (pow_ne_zero 2 A.ne'),
    log_mul (exp_pos _).ne' B.ne',log_exp,log_pow]
  ring

theorem real_log_lim : Tendsto (fun a=>realLog a/a^2) punct (𝓝 (-7*π^2/12)) := by
  have T := ((scaled_reg 1).const_mul 2).sub (scaled_reg 3)
  rw [show 2*(π^2/12*(1:ℝ)^2)-π^2/12*3^2= -7*π^2/12 by ring] at T
  apply T.congr'
  exact Eventually.of_forall (fun a=>by simp [realLog];ring)

theorem virt_log_lim : Tendsto (fun a=>virtLog a/a^2) punct (𝓝 (-π^2/12)) := by
  have T := ((scaled_reg (-1)).add ((scaled_reg 1).const_mul 2)).sub (scaled_reg 2)
  rw [show π^2/12*(-1:ℝ)^2+2*(π^2/12*1^2)-π^2/12*2^2= -π^2/12 by ring] at T
  apply T.congr'
  exact Eventually.of_forall (fun a=>by simp [virtLog];ring)

theorem real_norm_lim : Tendsto (fun a=>(realNorm a-1)/a^2) punct (𝓝 (-7*π^2/12)) := by
  have T := exp_quadratic realLog _ real_log_lim
  have B : ∀ᶠ a in punct, |a|<1/4 := id_lim.abs.eventually_lt_const (by norm_num)
  apply T.congr'
  filter_upwards [B] with a ha
  have H := abs_lt.mp ha
  have P : 0<realNorm a := by
    unfold realNorm
    exact div_pos (mul_pos (exp_pos _) (pow_pos (Gamma_pos_of_pos (by linarith)) _))
      (Gamma_pos_of_pos (by linarith))
  rw [←real_log_eq ha,exp_log P]

theorem virt_norm_lim : Tendsto (fun a=>(virtNorm a-1)/a^2) punct (𝓝 (-π^2/12)) := by
  have T := exp_quadratic virtLog _ virt_log_lim
  have B : ∀ᶠ a in punct, |a|<1/4 := id_lim.abs.eventually_lt_const (by norm_num)
  apply T.congr'
  filter_upwards [B] with a ha
  have H := abs_lt.mp ha
  have P : 0<virtNorm a := by
    unfold virtNorm
    exact div_pos (mul_pos (mul_pos (exp_pos _) (Gamma_pos_of_pos (by linarith)))
      (pow_pos (Gamma_pos_of_pos (by linarith)) _)) (Gamma_pos_of_pos (by linarith))
  rw [←virt_log_eq ha,exp_log P]

theorem cosine_lim : Tendsto (fun a=>(cos (π*a)-1)/a^2) punct (𝓝 (-π^2/2)) := by
  have H := ((id_lim.pow 2).const_mul (π^4/24)).const_add (-π^2/2)
  simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have D : 0<a^2:=sq_pos_of_ne_zero ha
    apply (le_div_iff₀ D).mpr
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=π*a)]
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have D : 0<a^2:=sq_pos_of_ne_zero ha
    apply (div_le_iff₀ D).mpr
    nlinarith [Real.cos_le_one_sub_sq_div_two_add_pow_four (π*a)]

theorem virt_timelike_lim :
    Tendsto (fun a=>(virtNorm a*cos (π*a)-1)/a^2) punct (𝓝 (-7*π^2/12)) := by
  have C : Tendsto (fun a=>cos (π*a)) punct (𝓝 1) := by
    have A : Tendsto cos (𝓝 0) (𝓝 (cos 0)) := continuous_cos.continuousAt.tendsto
    have B : Tendsto (fun a:ℝ=>π*a) punct (𝓝 0) := by simpa using id_lim.const_mul π
    simpa only [Function.comp_def,cos_zero] using A.comp B
  have H := (C.mul virt_norm_lim).add cosine_lim
  rw [show 1*(-π^2/12)+(-π^2/2)= -7*π^2/12 by ring] at H
  apply H.congr'
  exact Eventually.of_forall (fun a=>by dsimp;ring)

#print axioms real_norm_lim
#print axioms virt_timelike_lim
end AdS5CFT4.Perturbative.InclusiveBPS

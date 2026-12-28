import AdS5CFT4.Localization.CommutingShellPolar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
/-! # Genuine angular Poisson integral, no assigned log formula
Use the absolutely summable real part of the actual complex
geometric series inside its unit disk. Its integral over the
half-circle is determined by ordinary cos(n θ) integrals.
This proves the required positive denominator angular moment.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellPoisson
open CommutingShellPolar

def D(q t:ℝ):ℝ:=1-2*q*cos t+q^2
def z(q t:ℝ):ℂ:=(q:ℂ)*Complex.exp ((t:ℂ)*Complex.I)
def geom(q t:ℝ):ℝ:=((1-z q t)⁻¹).re
def term(q:ℝ)(n:ℕ)(t:ℝ):ℝ:=q^n*cos ((n:ℝ)*t)

theorem D_pos{q:ℝ}(Q0:0≤q)(Q1:q<1)(t:ℝ):0<D q t:=by
  have H:0<(1-q)^2:=sq_pos_of_pos (sub_pos.mpr Q1)
  have E:0≤2*q*(1-cos t):=by positivity [sub_nonneg.mpr (cos_le_one t)]
  unfold D;nlinarith only [H,E]
theorem z_norm(q t:ℝ):‖z q t‖=|q|:=by
  unfold z;rw [norm_mul,Complex.norm_exp,Complex.mul_re]
  simp [Real.norm_eq_abs]
theorem z_re(q t:ℝ):(z q t).re=q*cos t:=by
  unfold z;rw [Complex.exp_mul_I];simp [Complex.mul_re,Complex.add_re,Complex.cos_ofReal_re,Complex.sin_ofReal_im]
theorem z_im(q t:ℝ):(z q t).im=q*sin t:=by
  unfold z;rw [Complex.exp_mul_I];simp [Complex.mul_im,Complex.add_im,Complex.sin_ofReal_re,Complex.cos_ofReal_im]

theorem point_sum{q:ℝ}(Q0:0≤q)(Q1:q<1)(t:ℝ):HasSum (fun n:ℕ ↦term q n t) (geom q t):=by
  have H:=hasSum_geometric_of_norm_lt_one (show ‖z q t‖<1 by rw [z_norm,abs_of_nonneg Q0];exact Q1)
  have E:=H.mapL Complex.reCLM
  have B:(fun n:ℕ ↦(z q t^n).re)=(fun n ↦term q n t):=by
    funext n;unfold z term
    rw [mul_pow,←Complex.exp_natCast_mul,show (n:ℂ)*((t:ℂ)*Complex.I)=((n:ℝ)*t:ℝ)*Complex.I by push_cast;ring]
    rw [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
    ring
  simpa only [Function.comp_def,Complex.reCLM_apply,geom,B] using E
theorem geom_relation{q:ℝ}(Q0:0≤q)(Q1:q<1)(t:ℝ):
    2*geom q t-1=(1-q^2)/D q t:=by
  have P:D q t>0:=D_pos Q0 Q1 t
  have E:Complex.normSq (1-z q t)=D q t:=by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,z_re,z_im]
    unfold D;nlinarith only [congrArg (fun v:ℝ ↦q^2*v) (sin_sq_add_cos_sq t)]
  unfold geom
  rw [Complex.inv_re,E,Complex.sub_re,Complex.one_re,z_re]
  unfold D at P ⊢
  field_simp [P.ne'] <;>ring

def μ:Measure ℝ:=volume.restrict (Ioc (0:ℝ) π)
theorem termL1(q:ℝ)(n:ℕ):Integrable (term q n) μ:=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp (by unfold term;apply Continuous.intervalIntegrable;fun_prop)
theorem norm_bound{q:ℝ}(Q0:0≤q)(n:ℕ):(∫t:ℝ,‖term q n t‖ ∂μ)≤π*q^n:=by
  have H:∀ᵐt:ℝ ∂μ,‖term q n t‖≤q^n:=Eventually.of_forall (fun t ↦by
    unfold term;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg Q0 _)]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg Q0 n))
  have I:Integrable (fun _ :ℝ ↦q^n) μ:=by
    unfold μ;exact integrableOn_const (hs:=by simp [Real.volume_Ioc])
  calc _≤∫_:ℝ,q^n ∂μ:=integral_mono_ae (termL1 q n).norm I H
    _=π*q^n:=by simp [μ,Real.volume_Ioc,abs_of_pos pi_pos,pi_pos.le,mul_comm]
theorem geom_integral{q:ℝ}(Q0:0≤q)(Q1:q<1):(∫t:ℝ,geom q t ∂μ)=π:=by
  have D:Summable (fun n:ℕ ↦∫t:ℝ,‖term q n t‖ ∂μ):=
    Summable.of_nonneg_of_le (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _))
      (norm_bound Q0) ((hasSum_geometric_of_lt_one Q0 Q1).mul_left π).summable
  have E:=hasSum_integral_of_summable_integral_norm (termL1 q) D
  have H:(fun t:ℝ ↦∑'n:ℕ,term q n t)=geom q:=funext (fun t ↦(point_sum Q0 Q1 t).tsum_eq)
  rw [H] at E
  rw [←E.tsum_eq]
  have V(n:ℕ):(∫t:ℝ,term q n t ∂μ)=if n=0 then π else 0:=by
    unfold μ term;rw [integral_const_mul,←intervalIntegral.integral_of_le pi_pos.le,cosInt]
    by_cases N:n=0 <;>simp [N]
  simp_rw [V];simp
theorem poisson_integral{q:ℝ}(Q0:0≤q)(Q1:q<1):
    (∫t in (0:ℝ)..π,1/D q t)=π/(1-q^2):=by
  have M:0<1-q^2:=by nlinarith [mul_pos (sub_pos.mpr Q1) (show 0<1+q by linarith)]
  have CD:Continuous (D q):=by unfold D;fun_prop
  have C:Continuous (fun t:ℝ ↦1/D q t):=continuous_const.div CD (fun t ↦(D_pos Q0 Q1 t).ne')
  have G:Integrable (geom q) μ:=by apply Integrable.of_integral_ne_zero;rw [geom_integral Q0 Q1];exact pi_ne_zero
  have I:Integrable (fun _ :ℝ ↦(1:ℝ)) μ:=by unfold μ;exact integrableOn_const (hs:=by simp [Real.volume_Ioc])
  have H:(∫t:ℝ,2*geom q t-1 ∂μ)=(∫t:ℝ,(1-q^2)/D q t ∂μ):=
    integral_congr_ae (Eventually.of_forall (geom_relation Q0 Q1))
  rw [integral_sub (G.const_mul 2) I,integral_const_mul,geom_integral Q0 Q1] at H
  have V:(∫_:ℝ,(1:ℝ) ∂μ)=π:=by simp [μ,Real.volume_Ioc,pi_pos.le]
  rw [V] at H
  have E:(fun t:ℝ ↦(1-q^2)/D q t)=(fun t ↦(1-q^2)*(1/D q t)):=funext (fun t ↦by ring)
  rw [E,integral_const_mul] at H
  apply (eq_div_iff M.ne').mpr
  rw [mul_comm]
  rw [intervalIntegral.integral_of_le pi_pos.le]
  unfold μ at H
  linarith only [H]
#print axioms point_sum
#print axioms geom_integral
#print axioms poisson_integral
end AdS5CFT4.Localization.CommutingShellPoisson

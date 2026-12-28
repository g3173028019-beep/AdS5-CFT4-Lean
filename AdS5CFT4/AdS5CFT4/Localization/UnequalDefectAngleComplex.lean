import AdS5CFT4.Localization.UnequalDefectAngleHypergeom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! The selected measured real angular block equals the original
complex angular hypergeometric block for arbitrary nonzero w,
including the physical unit circle. No branch-dependent continuation
of its terminating polynomial is required. -/
noncomputable section
open Polynomial Complex Finset Real
namespace AdS5CFT4.Localization.UnequalDefect

lemma algMapR (x:ℝ):(algebraMap ℝ ℂ) x=(x:ℂ):=rfl

def xOfC(w:ℂ):ℂ :=(w+2+w⁻¹)/4
lemma xOfC_eq {w:ℂ}(W:w≠0):xOfC w=(w+1)^2/(4*w):=by
  unfold xOfC;field_simp [W];ring

theorem pull_aeval(s:ℕ){w:ℂ}(W:w≠0):
    aeval w (pull s)=w^s*aeval (xOfC w) (angGPoly s):=by
  unfold pull
  rw [map_sum,aeval_eq_sum_range' (show (angGPoly s).natDegree<s+1 from
    (angG_degree s).trans_lt (Nat.lt_succ_self s)),mul_sum]
  apply sum_congr rfl
  intro k K
  have H:k≤s:=by simpa using Finset.mem_range.mp K
  simp only [map_mul,map_pow,aeval_C,aeval_X,map_add,map_one,map_div₀,Algebra.smul_def,algMapR,map_natCast,map_ofNat,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [xOfC_eq W,div_pow,mul_pow,←pow_mul]
  have E:w^s=w^(s-k)*w^k:=by rw [←pow_add,Nat.sub_add_cancel H]
  rw [E]
  field_simp [pow_ne_zero k W]
  <;> ring

theorem original_complex_angle(s:ℕ){w:ℂ}(W:w≠0):
    aeval (xOfC w) (angGPoly s)=w⁻¹^s*(∑j∈range (s+1),(hypo s j:ℂ)*w^(2*j)):=by
  have E:=congrArg (fun p:ℝ[X]=>aeval w p) (actual_hypergeom_polynomial s)
  rw [pull_aeval s W,hypoPoly,map_sum] at E
  simp only [aeval_monomial,algMapR] at E
  rw [inv_pow,←E,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ W),one_mul]

lemma xOf_circle(t:ℝ):
    xOfC (Complex.exp ((t:ℂ)*I))=((1+Real.cos t)/2:ℝ):=by
  unfold xOfC
  rw [←Complex.exp_neg,show -((t:ℂ)*I)=(((-t:ℝ):ℂ)*I) by push_cast;ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    ←Complex.ofReal_cos,←Complex.ofReal_sin]
  push_cast
  ring

theorem measured_angle_is_original(s:ℕ)(t:ℝ):
    (normalizedAngle s ((1+Real.cos t)/2):ℂ)=
      (Complex.exp ((t:ℂ)*I))⁻¹^s*
        (∑j∈range (s+1),(hypo s j:ℂ)*(Complex.exp ((t:ℂ)*I))^(2*j)):=by
  rw [←original_complex_angle s (Complex.exp_ne_zero _),xOf_circle]
  have E:aeval (((1+Real.cos t)/2:ℝ):ℂ) (angGPoly s)=
      Complex.ofReal ((angGPoly s).eval ((1+Real.cos t)/2)):=by
    exact aeval_algebraMap_apply_eq_algebraMap_eval _ _

  rw [E,angG_eval]

#print axioms original_complex_angle
#print axioms measured_angle_is_original
end AdS5CFT4.Localization.UnequalDefect

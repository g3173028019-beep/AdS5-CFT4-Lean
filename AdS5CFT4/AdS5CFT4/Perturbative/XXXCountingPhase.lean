import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Trigonometric
/-! # Real XXX counting phase from the actual rational Bethe equation.
The self term is explicitly included on the RHS with a minus sign:
R_a(0)=-1. This prevents silently changing the integer/half-integer
quantization condition when passing to the logarithmic equations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Counting
open Real Complex Finset
def theta (a u:ℝ):ℝ:=2*Real.arctan (u/a)
def factor (a u:ℝ):ℂ:=((u:ℂ)+Complex.I*(a:ℂ))/((u:ℂ)-Complex.I*(a:ℂ))
theorem factor_zero {a:ℝ} (A:0<a):factor a 0=-1:=by
  unfold factor
  have H:Complex.I*(a:ℂ)≠0:=mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr A.ne')
  simp only [Complex.ofReal_zero,zero_add,zero_sub]
  field_simp [H] <;>ring
theorem factor_phase {a u:ℝ} (A:0<a):factor a u=-Complex.exp (-(theta a u:ℂ)*Complex.I):=by
  let t:=Real.arctan (u/a)
  have C:Real.cos t≠0:=(Real.cos_arctan_pos _).ne'
  have T:Real.sin t/Real.cos t=u/a:=by
    rw [←Real.tan_eq_sin_div_cos];exact Real.tan_arctan _
  have H:a*Real.sin t=u*Real.cos t:=by
    field_simp [A.ne',C] at T
    linarith
  have U:Real.cos t^2+Real.sin t^2=1:=Real.cos_sq_add_sin_sq _
  have D:(u:ℂ)-Complex.I*(a:ℂ)≠0:=by
    intro E
    have V:=congrArg Complex.im E
    simp [Complex.mul_im] at V
    exact A.ne' (by linarith)
  unfold factor theta
  change ((u:ℂ)+Complex.I*(a:ℂ))/((u:ℂ)-Complex.I*(a:ℂ)) =
    -Complex.exp (-((2*t:ℝ):ℂ)*Complex.I)
  rw [div_eq_iff D,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_two_mul,Real.sin_two_mul]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_neg]
    nlinarith [congrArg (fun x:ℝ=>2*Real.cos t*x) H,congrArg (fun x:ℝ=>u*x) U]
  · simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_neg]
    nlinarith [congrArg (fun x:ℝ=>2*Real.sin t*x) H,congrArg (fun x:ℝ=>a*x) U]
def counting (L M:ℕ) (roots:Fin M→ℝ) (u:ℝ):ℝ:=
  ((L:ℝ)*theta (1/2) u-∑ j,theta 1 (u-roots j))/(2*π)
/-- Actual rational Bethe equation, with the self factor incorporated. -/
def rational (L M:ℕ) (roots:Fin M→ℝ) (i:Fin M):Prop:=
  factor (1/2) (roots i)^L = -(∏ j,factor 1 (roots i-roots j))
/-- Real counting lattice; no arbitrary branch or log of a product.
Equivalence includes repeated roots as algebra, without claiming admissibility
of repeated-root Bethe vectors. -/
theorem phase_quantization (L M:ℕ) (roots:Fin M→ℝ) (i:Fin M):
    rational L M roots i ↔
      Complex.exp (-(2*π*counting L M roots (roots i):ℝ)*Complex.I) *
        (-1:ℂ)^L = (-1:ℂ)^(M+1):=by
  unfold rational
  simp_rw [factor_phase (by norm_num : (0:ℝ)<1/2),factor_phase (by norm_num : (0:ℝ)<1)]
  rw [neg_eq_neg_one_mul,mul_pow,←Complex.exp_nat_mul]
  have P:(∏ j:Fin M,-Complex.exp (-(theta 1 (roots i-roots j):ℂ)*Complex.I)) =
      (-1:ℂ)^M * Complex.exp (∑ j:Fin M,-(theta 1 (roots i-roots j):ℂ)*Complex.I):=by
    have Q:(∏ j:Fin M,-Complex.exp (-(theta 1 (roots i-roots j):ℂ)*Complex.I)) =
        ∏ j:Fin M,(-1:ℂ)*Complex.exp (-(theta 1 (roots i-roots j):ℂ)*Complex.I):=by
      apply Finset.prod_congr rfl;intro j _;rw [neg_one_mul]
    rw [Q,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Complex.exp_sum]
  rw [P]
  let z:ℂ:=∑ j:Fin M,-(theta 1 (roots i-roots j):ℂ)*Complex.I
  have E:-(2*π*counting L M roots (roots i):ℝ)*Complex.I=
      (L:ℂ)*(-(theta (1/2) (roots i):ℂ)*Complex.I)-z:=by
    unfold counting z
    push_cast
    simp only [←Finset.sum_mul,Finset.sum_neg_distrib]
    field_simp [Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
  rw [E,Complex.exp_sub]
  have N:Complex.exp z≠0:=Complex.exp_ne_zero _
  rw [div_mul_eq_mul_div,div_eq_iff N,pow_succ]
  constructor <;>intro H <;>linear_combination (norm:=ring) H
end AdS5CFT4.Perturbative.XXX.Counting
#print axioms AdS5CFT4.Perturbative.XXX.Counting.factor_phase
#print axioms AdS5CFT4.Perturbative.XXX.Counting.phase_quantization

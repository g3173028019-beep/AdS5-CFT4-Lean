import AdS5CFT4.SUSY.IndexLetterTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
/-! # A real uniform majorant for the entire four-fugacity Cardy sum
Absolute values must be taken on the *original* trace numerator, which has
no constant term. Separating 1 from the factored 1−f loses exponential
decay at large winding. The cancellation in (1−e⁻ˣ)²≥x² e⁻ˣ follows
directly from 2 sinh(x/2)≥x, for arbitrary complex phases. -/
open Real BigOperators Finset
noncomputable section
namespace AdS5CFT4.SUSY.IndexCardy
open OneLetter
theorem sinh_bound(x:ℝ)(h:0≤x):x^2*Real.exp (-x)≤(1-Real.exp (-x))^2:=by
  have A:=Real.self_le_sinh_iff.mpr (show 0≤x/2 by positivity)
  rw [Real.sinh_eq] at A
  have P:Real.exp (x/2)*Real.exp (-(x/2))=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have D:Real.exp (-(x/2))*Real.exp (-(x/2))=Real.exp (-x):=by rw [←Real.exp_add];congr 1;ring
  have H:x*Real.exp (-(x/2))≤1-Real.exp (-x):=by
    have G:=mul_le_mul_of_nonneg_right A (Real.exp_pos (-(x/2))).le
    nlinarith [P,D]
  calc x^2*Real.exp (-x)=(x*Real.exp (-(x/2)))^2:=by rw [←D];ring
       _≤_:=pow_le_pow_left₀ (by positivity) H 2
theorem five(a b c d e:ℂ):‖a-b-c-d+e‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖:=by
  have A:=norm_sub_le a b;have B:=norm_sub_le (a-b) c;have C:=norm_sub_le (a-b-c) d
  linarith [norm_add_le (a-b-c-d) e]
theorem numBound {r:ℝ}(hr:0≤r)(top:r≤1)(p q:ℂ)(Y:Fin 3→ℂ)(P:‖p‖≤r)(Q:‖q‖≤r)(H:∀i,‖Y i‖≤r):
    ‖numer p q Y‖≤10*r:=by
  have V(i:Fin 3):‖pair Y i‖≤r:=by
    fin_cases i <;>change ‖_*_‖≤_ <;>rw [norm_mul] <;>apply (mul_le_mul (H _) (H _) (norm_nonneg _) hr).trans <;>nlinarith [mul_nonneg hr (sub_nonneg.mpr top)]
  have S (x:Fin 3→ℂ)(K:∀i,‖x i‖≤r):‖∑i,x i‖≤3*r:=calc
    _≤∑i,‖x i‖:=norm_sum_le _ _
    _≤∑_i:Fin 3,r:=sum_le_sum (fun i _↦K i)
    _=3*r:=by simp [Fin.sum_univ_three] <;>ring
  have D:‖2*p*q‖≤2*r:=by
    simp only [norm_mul,Complex.norm_ofNat]
    calc 2*‖p‖*‖q‖≤2*r*r:=by gcongr
         _≤_:=by nlinarith [mul_nonneg hr (sub_nonneg.mpr top)]
  exact (five _ _ _ _ _).trans (by linarith [S Y H,S (pair Y) V])
theorem fBound (d t:ℝ)(hd:0<d)(ht:0<t)(p q:ℂ)(Y:Fin 3→ℂ)
    (P:‖p‖≤Real.exp (-(d*t)))(Q:‖q‖≤Real.exp (-(d*t)))(H:∀i,‖Y i‖≤Real.exp (-(d*t))):
    t^2*‖f p q Y‖≤10/d^2:=by
  let r:=Real.exp (-(d*t))
  have rpos:0<r:=Real.exp_pos _
  have rlt:r<1:=Real.exp_lt_one_iff.mpr (by nlinarith)
  have L(z:ℂ)(Z:‖z‖≤r):1-r≤‖1-z‖:=by
    have T:=norm_sub_norm_le (1:ℂ) z;simp only [norm_one] at T;linarith
  have dPos:0<(1-r)^2:=sq_pos_of_pos (sub_pos.mpr rlt)
  have den: (1-r)^2≤‖1-p‖*‖1-q‖:=by rw [sq];exact mul_le_mul (L p P) (L q Q) (sub_nonneg.mpr rlt.le) (norm_nonneg _)
  rw [f,norm_div,norm_mul,mul_div_assoc']
  apply (div_le_iff₀ (lt_of_lt_of_le dPos den)).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  have N:=numBound rpos.le rlt.le p q Y P Q H
  have G:=sinh_bound (d*t) (mul_pos hd ht).le
  change (d*t)^2*r≤(1-r)^2 at G
  calc
    _≤(d*t)^2*(10*r):=by nlinarith [mul_nonneg (sq_nonneg (d*t)) (sub_nonneg.mpr N)]
    _≤10*(‖1-p‖*‖1-q‖):=by nlinarith
#print axioms fBound
end AdS5CFT4.SUSY.IndexCardy

import AdS5CFT4.Localization.DefectTopGramLimit
import Mathlib.Algebra.Polynomial.Eval.Degree
/-! The weak and strong insertion scales are related by a true monic
rescaling of the finite-L Gram primaries. Normalized three-point
coefficients are exactly independent of that positive scale choice. -/
open Real Polynomial MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

def rescaled(c:ℝ)(n:ℕ)(p:ℝ[X]):ℝ[X]:=C (c^n)*p.comp (C c⁻¹*X)

theorem rescaled_eval(c:ℝ)(n:ℕ)(p:ℝ[X])(x:ℝ):
    (rescaled c n p).eval x=c^n*p.eval (c⁻¹*x):=by simp [rescaled,eval_comp]

theorem rescaled_mul(c:ℝ)(n m:ℕ)(p q:ℝ[X]):
    rescaled c (n+m) (p*q)=rescaled c n p*rescaled c m q:=by
  unfold rescaled
  rw [pow_add,map_mul,mul_comp];ring

theorem rescaled_power{c:ℝ}(H:0<c)(n:ℕ):rescaled c n (X^n)=X^n:=by
  unfold rescaled
  rw [pow_comp,X_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,←mul_pow,mul_inv_cancel₀ H.ne',one_pow,map_one,one_mul]

theorem read_scaled(L t:ℝ){c:ℝ}(H:0<c)(n:ℕ)(p:ℝ[X]):
    E L (c*t) (rescaled c n p)=c^n*E L t p:=by
  rw [E_apply,E_apply];unfold read
  simp_rw [rescaled_eval,show ∀y:ℝ,c⁻¹*(c*t*y)=t*y by intro y;field_simp [H.ne'] <;> ring,mul_assoc,integral_const_mul]
  ring

theorem primary_scaled{L t c:ℝ}(H:0<L)(T:0<t)(K:0<c)(n:ℕ):
    primary (E L (c*t)) n=rescaled c n (primary (E L t) n):=by
  apply Eq.symm
  apply unique_primary (E L (c*t)) (fun p P↦E_positive H (mul_pos K T) P) n
  · unfold rescaled
    rw [coeff_C_mul,comp_C_mul_X_coeff,primary_top,one_mul,←mul_pow,mul_inv_cancel₀ K.ne',one_pow]
  · intro j J
    unfold rescaled
    rw [coeff_C_mul,comp_C_mul_X_coeff,primary_high _ n j J,zero_mul,mul_zero]
  · intro j
    rw [←rescaled_power K j.val,←rescaled_mul,read_scaled L t K,primary_lower _ (fun p P↦E_positive H T P) n j,mul_zero]

theorem norm_scaled{L t c:ℝ}(H:0<L)(T:0<t)(K:0<c)(n:ℕ):
    norm (E L (c*t)) n=c^(n+n)*norm (E L t) n:=by
  unfold norm
  rw [primary_scaled H T K,pow_two,←rescaled_mul,read_scaled L t K,pow_two]

theorem triple_scaled{L t c:ℝ}(H:0<L)(T:0<t)(K:0<c)(p q r:ℕ):
    E L (c*t) (primary (E L (c*t)) p*primary (E L (c*t)) q*primary (E L (c*t)) r)=
      c^(p+q+r)*E L t (primary (E L t) p*primary (E L t) q*primary (E L t) r):=by
  rw [primary_scaled H T K,primary_scaled H T K,primary_scaled H T K,←rescaled_mul,←rescaled_mul,
    read_scaled L t K]

theorem three_scale_invariant{L t c:ℝ}(H:0<L)(T:0<t)(K:0<c)(p q r:ℕ):
    three (E L (c*t)) p q r=three (E L t) p q r:=by
  unfold three
  rw [triple_scaled H T K,norm_scaled H T K,norm_scaled H T K,norm_scaled H T K]
  rw [show c^(p+p)*norm (E L t) p*(c^(q+q)*norm (E L t) q)*(c^(r+r)*norm (E L t) r)=
      (c^(p+q+r))^2*(norm (E L t) p*norm (E L t) q*norm (E L t) r) by
      rw [←pow_mul,show (p+q+r)*2=p+p+q+q+r+r by omega]
      simp only [pow_add];ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (pow_nonneg K.le _)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ K.ne')

theorem weak_strong_scale{L:ℝ}(H:0<L)(p q r:ℕ):three (E L (sqrt L)) p q r=three (E L 2) p q r:=by
  have T:=three_scale_invariant H (t:=2) (by norm_num) (c:=sqrt L/2) (by positivity) p q r
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at T
  exact T

#print axioms primary_scaled
#print axioms weak_strong_scale
end AdS5CFT4.Localization.DefectTopFunctional

import AdS5CFT4.Localization.WilsonZeroSimple
import AdS5CFT4.Localization.Planar
import AdS5CFT4.Localization.Center
/-! The entire finite-rank extension is matched on the original measured
physical circle, not an unrelated polynomial with the same sign pattern.
N=n+1; removing the U(1) center only changes the nonvanishing exponential. -/
noncomputable section
open Real Complex Polynomial Finset
namespace AdS5CFT4.Localization.WilsonZeros
def scale(n:ℕ):ℝ:=1/(4*((n:ℝ)+1))
def coeffSU(n:ℕ):ℝ:=(n:ℝ)/(8*((n:ℝ)+1)^2)
def W(n:ℕ)(z:ℂ):ℂ:=Complex.exp ((coeffSU n:ℂ)*z)*value n ((scale n:ℂ)*z)/((n:ℂ)+1)
def D(n:ℕ)(z:ℂ):ℂ:=Complex.exp ((coeffSU n:ℂ)*z)*
    ((coeffSU n:ℂ)*value n ((scale n:ℂ)*z)+(scale n:ℂ)*(cp n).derivative.eval ((scale n:ℂ)*z))/((n:ℂ)+1)
theorem scale_pos(n:ℕ):0<scale n:=by unfold scale;positivity
theorem rank_ne(n:ℕ):((n:ℂ)+1)≠0:=by exact_mod_cast (Nat.succ_ne_zero n)
theorem eval_associated(n:ℕ)(x:ℝ):rVal n x=associatedAtNeg (n+1) x:=by
  unfold rVal poly GapRank.AP associatedAtNeg
  simp [eval_finsetSum]
  apply sum_congr rfl;intro j _;ring
theorem measured(n:ℕ){lam:ℝ}(L:0≤lam):
    W n (lam:ℂ)=(wilsonSU (n+1) (sqrt (lam/(4*((n:ℝ)+1)))):ℂ):=by
  have H:Real.exp (coeffSU n*lam)*associatedAtNeg (n+1) (scale n*lam)/((n:ℝ)+1)=
      wilsonSU (n+1) (sqrt (lam/(4*((n:ℝ)+1)))):=by
    rw [wilsonSU_factor _ (Nat.succ_pos _),wilson_associated,sq_sqrt (by positivity)]
    push_cast
    rw [show scale n*lam=lam/(4*((n:ℝ)+1)) by unfold scale;ring]
    rw [show coeffSU n*lam=-(lam/(4*((n:ℝ)+1)))/(2*((n:ℝ)+1))+(lam/(4*((n:ℝ)+1)))/2 by
      unfold coeffSU;field_simp;ring,Real.exp_add]
    ring
  rw [←H]
  unfold W
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,value_real,eval_associated]
  push_cast <;> rfl

theorem derives(n:ℕ)(z:ℂ):HasDerivAt (W n) (D n z) z:=by
  have H:HasDerivAt (fun w:ℂ↦(scale n:ℂ)*w) (scale n:ℂ) z:=by
    simpa using (hasDerivAt_id' z).const_mul (scale n:ℂ)
  have P:HasDerivAt (fun w:ℂ↦value n ((scale n:ℂ)*w))
      ((cp n).derivative.eval ((scale n:ℂ)*z)*(scale n:ℂ)) z:=
    ((cp n).hasDerivAt ((scale n:ℂ)*z)).comp z H
  have E:HasDerivAt (fun w:ℂ↦Complex.exp ((coeffSU n:ℂ)*w))
    (Complex.exp ((coeffSU n:ℂ)*z)*(coeffSU n:ℂ)) z:=by
    simpa using ((hasDerivAt_id' z).const_mul (coeffSU n:ℂ)).cexp
  unfold W D
  convert (E.mul P).div_const ((n:ℂ)+1) using 1 <;>ring
theorem entire_W(n:ℕ)(z:ℂ):AnalyticAt ℂ (W n) z:=by
  have H:AnalyticAt ℂ (fun w:ℂ↦(scale n:ℂ)*w) z:=by fun_prop
  have P:AnalyticAt ℂ (fun w:ℂ↦value n ((scale n:ℂ)*w)) z:=H.aeval_polynomial (cp n)
  have E:AnalyticAt ℂ (fun w:ℂ↦Complex.exp ((coeffSU n:ℂ)*w)) z:=by fun_prop
  exact (E.mul P).div (analyticAt_const (v:=((n:ℂ)+1))) (rank_ne n)
theorem W_zero_iff(n:ℕ)(z:ℂ):W n z=0↔value n ((scale n:ℂ)*z)=0:=by
  unfold W;rw [div_eq_zero_iff];simp [Complex.exp_ne_zero,rank_ne]
theorem W_negative_simple {n:ℕ}{z:ℂ}(H:W n z=0):z.im=0∧z.re<0∧deriv (W n) z≠0:=by
  have P:=(W_zero_iff n z).mp H
  have Q:=root_negative_simple (show (cp n).eval ((scale n:ℂ)*z)=0 from P)
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero] at Q
  refine ⟨(mul_eq_zero.mp Q.1).resolve_left (scale_pos n).ne', neg_of_mul_neg_right Q.2.1 (scale_pos n).le,?_⟩
  rw [(derives n z).deriv]
  unfold D
  rw [P,mul_zero,zero_add]
  have S:(scale n:ℂ)≠0:=by exact_mod_cast (scale_pos n).ne'
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero S Q.2.2)) (rank_ne n)
def response(n:ℕ)(z:ℂ):ℂ:=z/(2*(π:ℂ)^2)*(deriv (W n) z/W n z)
theorem logderiv_sum {n:ℕ}{z:ℂ}(H:W n z≠0):
    deriv (W n) z/W n z=(coeffSU n:ℂ)+(scale n:ℂ)*((cp n).roots.map (fun r↦1/((scale n:ℂ)*z-r))).sum:=by
  have J:value n ((scale n:ℂ)*z)≠0:=fun E↦H ((W_zero_iff n z).mpr E)
  rw [(derives n z).deriv]
  unfold D W
  have P: (cp n).derivative.eval ((scale n:ℂ)*z)=value n ((scale n:ℂ)*z)*
      ((cp n).roots.map (fun r↦1/((scale n:ℂ)*z-r))).sum:=
    (IsAlgClosed.splits (cp n)).eval_derivative_eq_eval_mul_sum J
  rw [P]
  generalize h : value n ((scale n:ℂ)*z)=v at J ⊢
  generalize he:Complex.exp ((coeffSU n:ℂ)*z)=e
  have E:e≠0:=he ▸ Complex.exp_ne_zero _
  generalize hs:((cp n).roots.map (fun r↦1/((scale n:ℂ)*z-r))).sum=s
  field_simp [E,rank_ne,J] <;> ring
#print axioms measured
#print axioms W_negative_simple
#print axioms logderiv_sum
end AdS5CFT4.Localization.WilsonZeros

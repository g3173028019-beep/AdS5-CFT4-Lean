import AdS5CFT4.Localization.TwistedBetheStandard
/-! The genuine standard torus point set has mn distinct
classes modulo periods 1 and τ when Imτ>0. In particular the
grid solution does not disguise coincident eigenvalues.
The chemical-potential divisor poles remain separately excluded. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
def alpha(m n r:ℕ)(p:Label m n):ℝ:=(p.1.val:ℝ)/m+(p.2.val:ℝ)*r/(m*n)
def beta(m n:ℕ)(p:Label m n):ℝ:=(p.2.val:ℝ)/n
theorem chart {m n:ℕ}(M : 0 < m)(N : 0 < n)(τ:ℂ)(r:ℕ)(p:Label m n):
    rawPoint τ m n r p=(alpha m n r p:ℂ)+(beta m n p:ℂ)*τ:=by
  unfold rawPoint point stepY alpha beta
  push_cast
  field_simp [show (m:ℂ)≠0 by exact_mod_cast M.ne',show (n:ℂ)≠0 by exact_mod_cast N.ne']
  ring
theorem beta_range {m n:ℕ}(N : 0 < n)(p:Label m n):0≤beta m n p ∧ beta m n p<1:=by
  unfold beta
  constructor
  · positivity
  · apply (div_lt_one (by exact_mod_cast N)).mpr
    exact_mod_cast p.2.isLt
theorem frac_integer_zero {x y:ℝ}(X:0≤x∧x<1)(Y:0≤y∧y<1)(k:ℤ)(H:x-y=k):k=0:=by
  have A:(-1:ℝ)<(k:ℝ):=by linarith [X.1,Y.2]
  have B:(k:ℝ)<1:=by linarith [X.2,Y.1]
  have K:(-1:ℤ)<k:=by exact_mod_cast A
  have L:k<1:=by exact_mod_cast B
  omega
theorem grid_distinct {τ:ℂ}(T:0<τ.im){m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ)
    (p q:Label m n)(a b:ℤ)
    (E:rawPoint τ m n r p-rawPoint τ m n r q=(a:ℂ)+(b:ℂ)*τ):p=q ∧ a=0 ∧ b=0:=by
  rw [chart M N τ r p,chart M N τ r q] at E
  have H:=congrArg Complex.im E
  simp only [sub_im,add_im,ofReal_im,mul_im,ofReal_re,intCast_im,intCast_re,zero_mul,add_zero,zero_add] at H
  have J:beta m n p-beta m n q=(b:ℝ):=by
    apply mul_right_cancel₀ T.ne'
    linarith [H]
  have B:=frac_integer_zero (beta_range N p) (beta_range N q) b J
  rw [B,Int.cast_zero,sub_eq_zero] at J
  have K:p.2=q.2:=by
    apply Fin.ext
    unfold beta at J
    have F:(p.2.val:ℝ)=(q.2.val:ℝ):=(div_left_inj₀ (show (n:ℝ)≠0 by positivity)).mp J
    exact_mod_cast F
  rw [B,Int.cast_zero,zero_mul,add_zero] at E
  have V:=congrArg Complex.re E
  simp only [sub_re,add_re,ofReal_re,mul_re,ofReal_im,zero_mul,sub_zero,intCast_re,J] at V
  unfold alpha at V
  rw [K] at V
  have D:(p.1.val:ℝ)/m-(q.1.val:ℝ)/m=(a:ℝ):=by linarith
  have A:=frac_integer_zero
    ⟨by positivity, (div_lt_one (by exact_mod_cast M)).mpr (by exact_mod_cast p.1.isLt)⟩
    ⟨by positivity, (div_lt_one (by exact_mod_cast M)).mpr (by exact_mod_cast q.1.isLt)⟩ a D
  rw [A,Int.cast_zero,sub_eq_zero] at D
  have P:p.1=q.1:=by
    apply Fin.ext
    have F:(p.1.val:ℝ)=(q.1.val:ℝ):=(div_left_inj₀ (show (m:ℝ)≠0 by positivity)).mp D
    exact_mod_cast F
  exact ⟨Prod.ext P K,A,B⟩
#print axioms grid_distinct
end AdS5CFT4.Localization.TwistedBethe

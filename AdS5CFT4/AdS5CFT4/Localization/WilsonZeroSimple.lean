import AdS5CFT4.Localization.WilsonZeroRecurrence
/-! Actual all-rank reality and simplicity of the associated Laguerre
zeros. Use the same positive imaginary/derivative Wronskian mechanism
as the independently checked Hahn Bethe polynomials, generalized to
this exact nonzero diagonal and positive rank-dependent spectral slope.
No equality between the Hahn and Laguerre physical measures is used. -/
noncomputable section
open Real Complex Polynomial
namespace AdS5CFT4.Localization.WilsonZeros
def current(n:ℕ)(z:ℂ):ℝ:=(value n z).re*(value (n+1) z).im-(value n z).im*(value (n+1) z).re
def mass:ℕ→ℂ→ℝ
  | 0,_=>1
  | n+1,z=>normSq (value (n+1) z)/(n+2:ℝ)+mass n z
theorem mass_pos(n:ℕ)(z:ℂ):0 < mass n z:=by
  induction n with
  |zero=>simp [mass]
  |succ n ih=>exact add_pos_of_nonneg_of_pos (div_nonneg (normSq_nonneg _) (by positivity)) ih
theorem current_next(n:ℕ)(z:ℂ):
    current (n+1) z=z.im*(normSq (value (n+1) z)/(n+2:ℝ))+current n z:=by
  unfold current
  rw [value_rec]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    ←Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,normSq_apply,Complex.re_ofNat,Complex.im_ofNat]
  ring
theorem current_mass(n:ℕ)(z:ℂ):current n z=z.im*mass n z:=by
  induction n with
  |zero=>simp [current,value_zero,value_one,mass]
  |succ n ih=>rw [current_next,ih,mass];ring
theorem root_real {n:ℕ}{z:ℂ}(H:value n z=0):z.im=0:=by
  cases n with
  |zero=>rw [value_zero] at H;norm_num at H
  |succ n=>have E:=current_mass n z
           unfold current at E
           rw [H] at E
           simp only [zero_re,zero_im,mul_zero,sub_self] at E
           exact (mul_eq_zero.mp E.symm).resolve_right (mass_pos n z).ne'
def rVal(n:ℕ)(x:ℝ):ℝ:=(poly n).eval x
def rDer(n:ℕ)(x:ℝ):ℝ:=(poly n).derivative.eval x
theorem rVal_rec(n:ℕ)(x:ℝ):
    rVal (n+2) x=(2+x/(n+2:ℝ))*rVal (n+1) x-rVal n x:=by
  unfold rVal
  rw [poly_rec]
  simp only [eval_sub,eval_mul,eval_add,eval_C,eval_X]
  ring
theorem rDer_rec(n:ℕ)(x:ℝ):
    rDer (n+2) x=rVal (n+1) x/(n+2:ℝ)+(2+x/(n+2:ℝ))*rDer (n+1) x-rDer n x:=by
  unfold rDer rVal
  rw [poly_rec]
  simp only [derivative_sub,derivative_mul,derivative_add,derivative_C,derivative_X,zero_mul,zero_add,mul_one,eval_sub,eval_mul,eval_add,eval_C,eval_X]
  ring
def wronskian(n:ℕ)(x:ℝ):ℝ:=rDer (n+1) x*rVal n x-rVal (n+1) x*rDer n x
theorem wronskian_next(n:ℕ)(x:ℝ):
    wronskian (n+1) x=(rVal (n+1) x)^2/(n+2:ℝ)+wronskian n x:=by
  unfold wronskian
  rw [rVal_rec,rDer_rec]
  ring
theorem wronskian_pos(n:ℕ)(x:ℝ):0 < wronskian n x:=by
  induction n with
  |zero=>norm_num [wronskian,rDer,rVal,poly_zero,poly_one]
  |succ n ih=>
    rw [wronskian_next]
    exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (by positivity)) ih
theorem r_simple {n:ℕ}{x:ℝ}(H:rVal n x=0):rDer n x≠0:=by
  cases n with
  |zero=>simp [rVal,poly_zero] at H
  |succ n=>intro E
           have P:=wronskian_pos n x
           unfold wronskian at P
           rw [H,E,zero_mul,zero_mul,sub_zero] at P
           exact (lt_irrefl _) P
theorem value_real(n:ℕ)(x:ℝ):value n (x:ℂ)=(rVal n x:ℂ):=by
  unfold value cp rVal
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x
theorem der_real(n:ℕ)(x:ℝ):(cp n).derivative.eval (x:ℂ)=(rDer n x:ℂ):=by
  unfold cp rDer
  rw [derivative_map,eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x
theorem root_negative_simple {n:ℕ}{z:ℂ}(H:(cp n).eval z=0):
    z.im=0 ∧ z.re < 0 ∧ (cp n).derivative.eval z≠0:=by
  have R:=root_real (show value n z=0 from H)
  have E:z=(z.re:ℂ):=by apply Complex.ext <;> simp [R]
  have V:value n (z.re:ℂ)=0:=by rw [←E];exact H
  rw [value_real] at V
  have A:rVal n z.re=0:=by exact_mod_cast V
  refine ⟨R,?_,?_⟩
  · by_contra! B
    exact (poly_pos n B).ne' A
  · rw [E,der_real]
    exact_mod_cast r_simple A
theorem cp_degree(n:ℕ):(cp n).natDegree=n:=by
  unfold cp
  rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,poly_degree]
theorem cp_ne(n:ℕ):cp n≠0:=by
  unfold cp;exact map_ne_zero (poly_nonzero n)
theorem roots_exact(n:ℕ):
    (cp n).roots.card=n ∧ (cp n).roots.Nodup ∧
    ∀z∈(cp n).roots,z.im=0∧z.re < 0:=by
  classical
  refine ⟨?_,?_,?_⟩
  · rw [←(IsAlgClosed.splits (cp n)).natDegree_eq_card_roots,cp_degree]
  · apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! H
    have J:=(one_lt_rootMultiplicity_iff_isRoot (cp_ne n)).mp H
    exact (root_negative_simple J.1).2.2 J.2
  · intro z H
    have J:=(mem_roots (cp_ne n)).mp H
    exact ⟨(root_negative_simple J).1,(root_negative_simple J).2.1⟩
#print axioms roots_exact
end AdS5CFT4.Localization.WilsonZeros

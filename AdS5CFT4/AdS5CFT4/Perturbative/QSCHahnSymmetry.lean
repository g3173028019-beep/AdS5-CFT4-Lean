import AdS5CFT4.Perturbative.QSCHahnPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
/-! # Uniqueness, reflection parity, physical cyclic normalization
A polynomial eigenfunction of the actual Baxter difference with value
zero at x=0 vanishes on the entire nonpositive integer ray, hence
vanishes identically. Reflection and the true nonzero leading
coefficient determine parity without assuming an even polynomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

theorem polynomial_zero (p:Polynomial ℂ)(l:ℂ)
    (Z:p.eval 0=0)(E:∀x:ℂ,D (fun z=>p.eval z) x=l*p.eval x):p=0:=by
  have A:p.eval (-1)=0:=by
    have T:=E 0
    norm_num [D,Z] at T
    exact T
  have B:∀n:ℕ,p.eval (-(n:ℂ))=0∧p.eval (-(n:ℂ)-1)=0:=by
    intro n
    induction n with
    | zero=>simpa using And.intro Z A
    | succ n ih=>
      have H:=E (-(n:ℂ)-1)
      dsimp only [D] at H
      rw [show -(n:ℂ)-1+1= -(n:ℂ) by ring,ih.1,ih.2] at H
      simp only [sub_zero,sub_self,mul_zero,zero_add] at H
      have N:((n:ℂ)+2)≠0:=by exact_mod_cast (show n+2≠0 by omega)
      have W:-(n:ℂ)-1-1≠0:=by rw [show -(n:ℂ)-1-1= -((n:ℂ)+2) by ring];exact neg_ne_zero.mpr N
      have P: p.eval (-(n:ℂ)-1-1)=0:=(mul_eq_zero.mp H).resolve_left (pow_ne_zero 2 W)
      push_cast
      rw [show -((n:ℂ)+1)= -(n:ℂ)-1 by ring]
      exact ⟨ih.2,P⟩
  apply Polynomial.eq_zero_of_infinite_isRoot
  have inj:Function.Injective (fun n:ℕ=> -(n:ℂ)):=by intro j k H;exact_mod_cast neg_injective H
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  exact (B n).1

theorem unique_normalized (p r:Polynomial ℂ)(l:ℂ)(Z:p.eval 0=r.eval 0)
    (E:∀x:ℂ,D (fun z=>p.eval z) x=l*p.eval x)
    (F:∀x:ℂ,D (fun z=>r.eval z) x=l*r.eval x):p=r:=by
  apply sub_eq_zero.mp
  apply polynomial_zero (p-r) l
  · simp [Z]
  · intro x
    have H:=E x
    have J:=F x
    dsimp only [D] at H J ⊢
    simp only [eval_sub]
    linear_combination H-J

theorem reflected_poly(S:ℕ):(fPoly S).comp (C 1-X)=C (f S 1)*fPoly S:=by
  apply unique_normalized _ _ ((S:ℂ)*(S+1:ℂ))
  · simp [eval_comp,f_eval,f_zero]
  · intro x
    simp only [eval_comp,eval_sub,eval_C,eval_X,f_eval]
    rw [Dreflect,eigen]
  · intro x
    simp only [eval_mul,eval_C,f_eval]
    rw [Dscale,eigen]
    ring

theorem one_minus_degree:(C 1-X:Polynomial ℂ).natDegree=1:=by
  have H:(C 1-X:Polynomial ℂ)=C (-1)*(X+C (-1)):=by simp only [map_neg,map_one];ring
  rw [H,natDegree_C_mul (by norm_num : (-1:ℂ)≠0),natDegree_X_add_C]
theorem one_minus_lc:(C 1-X:Polynomial ℂ).leadingCoeff= -1:=by
  have H:(C 1-X:Polynomial ℂ)=C (-1)*(X+C (-1)):=by simp only [map_neg,map_one];ring
  rw [H,leadingCoeff_mul,leadingCoeff_C,(monic_X_add_C (-1:ℂ)).leadingCoeff,mul_one]

theorem f_nonzero(S:ℕ):fPoly S≠0:=by
  intro H
  have T:=f_eval S 0
  rw [H,eval_zero,f_zero] at T
  norm_num at T

theorem f_one(S:ℕ):f S 1=(-1:ℂ)^S:=by
  have H:=congrArg Polynomial.leadingCoeff (reflected_poly S)
  rw [leadingCoeff_comp (by rw [one_minus_degree];decide),degree,one_minus_lc,
    leadingCoeff_mul,leadingCoeff_C] at H
  exact mul_right_cancel₀ (mt leadingCoeff_eq_zero.mp (f_nonzero S)) (by simpa only [mul_comm] using H.symm)

theorem reflection(S:ℕ)(x:ℂ):f S (1-x)=(-1:ℂ)^S*f S x:=by
  have H:=congrArg (fun p:Polynomial ℂ=>p.eval x) (reflected_poly S)
  simpa only [eval_comp,eval_sub,eval_C,eval_X,eval_mul,f_eval,f_one] using H
theorem sign_even(M:ℕ):(-1:ℂ)^(2*M)=1:=by rw [pow_mul];norm_num
theorem qEven(M:ℕ)(u:ℂ):q (2*M) (-u)=q (2*M) u:=by rw [q,rapidity_neg,reflection,sign_even,one_mul,q]
theorem q_minus(S:ℕ):q S (-I/2)=1:=by rw [q,rapidity_minus_half,f_zero]
theorem q_plus(S:ℕ):q S (I/2)=(-1:ℂ)^S:=by rw [q,rapidity_half,f_one]
theorem zero_momentum(M:ℕ):q (2*M) (I/2)/q (2*M) (-I/2)=1:=by rw [q_minus,q_plus,sign_even,div_one]

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.unique_normalized
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.reflection
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.zero_momentum

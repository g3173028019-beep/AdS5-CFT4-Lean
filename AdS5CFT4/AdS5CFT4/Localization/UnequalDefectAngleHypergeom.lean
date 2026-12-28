import AdS5CFT4.Localization.UnequalDefectAngleODE
/-! Solve the actual finite polynomial coefficient recurrence. Its even
coefficients are exactly the terminating Gauss recurrence (1/2,-s;
1/2-(s:ℝ)), and every odd coefficient vanishes. No fitted angular overlap
or extrapolated low-spin equation is used. -/
noncomputable section
open Polynomial Finset Real
namespace AdS5CFT4.Localization.UnequalDefect

def hypo(s:ℕ):ℕ→ℝ
 | 0 => 1
 | j+1 => hypo s j*((j:ℝ)+1/2)*((j:ℝ)-(s:ℝ))/(((j:ℝ)+1/2-(s:ℝ))*((j:ℝ)+1))

lemma hypo_step(s j:ℕ)(J:j<s):
    ((2*(j:ℝ))+2)*((2*(j:ℝ))+1-2*(s:ℝ))*hypo s (j+1)+
      ((2*(j:ℝ))+1)*(2*(s:ℝ)-2*(j:ℝ))*hypo s j=0:=by
  have A:(j:ℝ)<s:=by exact_mod_cast J
  have B:(j:ℝ)+1/2-(s:ℝ)≠0:=by
    have K:(j:ℝ)+1≤s:=by exact_mod_cast J
    linarith
  have C:(j:ℝ)+1≠0:=by positivity
  have E:hypo s (j+1)*(((j:ℝ)+1/2-(s:ℝ))*((j:ℝ)+1))=
      hypo s j*((j:ℝ)+1/2)*((j:ℝ)-(s:ℝ)):=by
    rw [hypo]
    exact div_mul_cancel₀ _ (mul_ne_zero B C)
  calc _=4*(hypo s (j+1)*(((j:ℝ)+1/2-(s:ℝ))*((j:ℝ)+1))-hypo s j*((j:ℝ)+1/2)*((j:ℝ)-(s:ℝ))):=by ring
    _=0:=by rw [E,sub_self,mul_zero]

lemma odd_vanish (s j:ℕ)(H:2*j+1≤2*s):(pull s).coeff (2*j+1)=0:=by
  induction j with
  | zero=>
    have A:s≠0:=by omega
    have B: -2*(s:ℝ)≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast A)
    have E:=angular_rec_head s
    simp only [mul_zero,zero_add]
    exact (mul_eq_zero.mp E).resolve_left B
  | succ j ih=>
    have B:2*j+1≤2*s:=by omega
    have A:=angular_rec s (2*j+1)
    rw [ih B,mul_zero,add_zero] at A
    have P:((↑(2*j+1):ℝ)+2)≠0:=by positivity
    have L:((↑(2*j+1):ℝ)+1-2*(s:ℝ))≠0:=by
      have T:(2*j+2)<2*s:=by omega
      exact sub_ne_zero.mpr (by exact_mod_cast T.ne)
    have Z:=(mul_eq_zero.mp A).resolve_left (mul_ne_zero P L)
    rwa [show 2*(j+1)+1=(2*j+1)+2 by omega]

lemma even_hypo (s j:ℕ)(J:j≤s):(pull s).coeff (2*j)=hypo s j:=by
  induction j with
  | zero=>
    simpa only [mul_zero,hypo,coeff_zero_eq_eval_zero] using pull_at_zero s
  | succ j IH=>
    have H:j<s:=by omega
    have A:=angular_rec s (2*j)
    rw [IH H.le] at A
    push_cast at A
    have B:=hypo_step s j H
    have P:((2*(j:ℝ))+2)≠0:=by positivity
    have L:((2*(j:ℝ))+1-2*(s:ℝ))≠0:=by
      have K:(2*j+1)<2*s:=by omega
      exact sub_ne_zero.mpr (by exact_mod_cast K.ne)
    have E:((2*(j:ℝ))+2)*((2*(j:ℝ))+1-2*(s:ℝ))*(pull s).coeff (2*j+2)=
      ((2*(j:ℝ))+2)*((2*(j:ℝ))+1-2*(s:ℝ))*hypo s (j+1):=by
      linear_combination A-B
    rw [show 2*(j+1)=2*j+2 by omega]
    exact mul_left_cancel₀ (mul_ne_zero P L) E

def hypoPoly(s:ℕ):ℝ[X]:=∑j∈range (s+1),monomial (2*j) (hypo s j)

lemma hypo_poly_coeff(s k:ℕ):
    (hypoPoly s).coeff k=
      if 2*(k/2)=k ∧ k/2≤s then hypo s (k/2) else 0:=by
  unfold hypoPoly
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply]
  by_cases H:2*(k/2)=k ∧ k/2≤s
  · rw [if_pos H,sum_eq_single (k/2)]
    · rw [if_pos H.1.symm]
    · intro j J N
      rw [if_neg];omega
    · intro J
      have K: k/2∈range (s+1):=Finset.mem_range.mpr (by have Q:=H.2;omega)
      exact (J K).elim
  · rw [if_neg H]
    apply sum_eq_zero
    intro j J
    have K:=Finset.mem_range.mp J
    rw [if_neg]
    omega

theorem actual_hypergeom_polynomial(s:ℕ):pull s=hypoPoly s:=by
  ext k
  rw [hypo_poly_coeff]
  by_cases H:k≤2*s
  · rcases Nat.mod_two_eq_zero_or_one k with E|E
    · have A:2*(k/2)=k:=by omega
      rw [if_pos ⟨A,by omega⟩]
      calc _=(pull s).coeff (2*(k/2)):=by rw [A]
        _=_:=even_hypo s (k/2) (by omega)
    · have A:2*(k/2)+1=k:=by omega
      rw [if_neg (by omega)]
      calc _=(pull s).coeff (2*(k/2)+1):=by rw [A]
        _=0:=odd_vanish s (k/2) (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by have Q:=pull_degree s;omega) , if_neg (by omega)]

theorem physical_angle_real(s:ℕ){w:ℝ}(W:w≠0):
    normalizedAngle s (xOf w)=w⁻¹^s*(∑j∈range (s+1),hypo s j*w^(2*j)):=by
  have E:=congrArg (fun p:ℝ[X]=>p.eval w) (actual_hypergeom_polynomial s)
  rw [pull_eval s W,angG_eval,hypoPoly,eval_finsetSum] at E
  simp only [eval_monomial] at E
  rw [inv_pow,←E,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ W),one_mul]

#print axioms actual_hypergeom_polynomial
#print axioms physical_angle_real
end AdS5CFT4.Localization.UnequalDefect

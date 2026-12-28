import AdS5CFT4.Perturbative.DefectEasyMass

/-! This is the literal SYM quadratic part in a single
uncondensed scalar W around the three background scalars.
The original potential is −1/4 ∑_{I,J}Tr[φ_I,φ_J]²;
each pair contributes twice, giving the −1/2 coefficient
here. The kinetic term Tr(∂W)²/2 gives the same Hessian
normalization. Derive rather than assume the double-commutator
readout of this potential. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Matrix AdS5CFT4.Localization.RankJumpNahm

theorem trace_bracket_pair(k n:ℕ)(T U V:Full k n):
    (U*bracket T V).trace=((bracket U T)*V).trace:=by
  unfold bracket
  rw [mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub,←Matrix.mul_assoc U T V]
  have E:(U*(V*T)).trace=((T*U)*V).trace:=by
    calc
      _=((U*V)*T).trace:=by rw [Matrix.mul_assoc]
      _=(T*(U*V)).trace:=Matrix.trace_mul_comm _ _
      _=_:=by rw [Matrix.mul_assoc]
  rw [E]

theorem trace_hessian(k n:ℕ)(T W:Full k n):
    (W*bracket T (bracket T W)).trace=-(bracket T W*bracket T W).trace:=by
  rw [trace_bracket_pair]
  have E:bracket W T= -bracket T W:=by unfold bracket; abel
  rw [E,Matrix.neg_mul,Matrix.trace_neg]

def bg(k n:ℕ)(z:ℝ)(i:Fin 3):Full k n:=
  ![block k n ((-(z:ℂ)⁻¹) • X k),
    block k n ((-(z:ℂ)⁻¹) • Y k),
    block k n ((-(z:ℂ)⁻¹) • Z k)] i

def literalPotential(k n:ℕ)(z:ℝ)(W:Full k n):ℂ:=
  (-1/2:ℂ)*∑i:Fin 3,(bracket (bg k n z i) W*bracket (bg k n z i) W).trace

theorem original_quartic_readout(k n:ℕ)(z:ℝ)(W:Full k n):
    literalPotential k n z W=(1/2:ℂ)*(W*Mass k n z W).trace:=by
  unfold literalPotential Mass
  simp only [Fin.sum_univ_three,bg,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,
    Matrix.mul_add,Matrix.trace_add,trace_hessian]
  ring

theorem bracket_scale(k n:ℕ)(T W:Full k n)(a:ℂ):
    bracket T (a • W)=a • bracket T W:=by
  unfold bracket
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem actual_quadratic(k n:ℕ)(z:ℝ)(W:Full k n)(a:ℂ):
    literalPotential k n z (a • W)=a^2*literalPotential k n z W:=by
  unfold literalPotential
  simp only [bracket_scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,←Finset.mul_sum,pow_two]
  ring

theorem actual_offdiag_quadratic(k n:ℕ)(z:ℝ)(A:Upper k n)(B:Lower k n)(a:ℂ):
    literalPotential k n z (a • off k n A B)=
      a^2*(((z:ℂ)⁻¹)^2*(((k:ℂ)^2-1)/4)/2)*
        (off k n A B*off k n A B).trace:=by
  rw [actual_quadratic,original_quartic_readout,true_offdiag_mass,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  ring

#print axioms original_quartic_readout
#print axioms actual_offdiag_quadratic
end AdS5CFT4.Perturbative.DefectEasy

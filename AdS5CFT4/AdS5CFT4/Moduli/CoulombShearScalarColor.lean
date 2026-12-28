import AdS5CFT4.Moduli.CoulombSoftKinetic
/-! Original finite-colour canonical scalar shear contraction. The
metric-independent scalar potential only contributes to the diagonal
stress at zero off-diagonal metric, so the selected shear row uses
the actual original trace with both conjugate root entries. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open Matrix Finset SoftRoot
open scoped BigOperators ComplexConjugate Matrix

theorem raw_trace_pair{N:ℕ}{a b:Fin N}(ab:a≠b)(p q:ℂ):
 (rawRoot a b p*rawRoot a b q).trace=p*conj q+conj p*q:=by
 unfold rawRoot
 simp only [Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,CoulombThreshold.trace_units]
 simp [ab,ab.symm,add_comm]

theorem actual_matrix_shear {N:ℕ}{g:ℝ}(gp:0<g){a b:Fin N}(ab:a≠b)
 (u:RealSix)(U:massSq u=1)(p q:ℂ):
 (∑I,((heavy g a b u p I)*(heavy g a b u q I)).trace.re)/g^2=
 (p*conj q+conj p*q).re:=by
 have E(I:Fin 6):((heavy g a b u p I)*(heavy g a b u q I)).trace.re=
   g^2*u I^2*(p*conj q+conj p*q).re:=by
  simp only [heavy,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,raw_trace_pair ab,smul_eq_mul,
   Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  ring
 simp_rw [E]
 rw [←sum_mul,←mul_sum]
 change (g^2*massSq u*(p*conj q+conj p*q).re)/g^2=_
 rw [U]
 field_simp [gp.ne']

theorem actual_scalar_square {N:ℕ}{g:ℝ}(gp:0<g){a b:Fin N}(ab:a≠b)
 (u:RealSix)(U:massSq u=1)(w:ℂ):
 (∑I,((heavy g a b u w I)*(heavy g a b u w I)).trace.re)/g^2=2*‖w‖^2:=by
 rw [actual_matrix_shear gp ab u U,mul_comm (conj w) w,Complex.mul_conj',Complex.add_re,←Complex.ofReal_pow,Complex.ofReal_re]
 ring

#print axioms actual_matrix_shear
#print axioms actual_scalar_square
end AdS5CFT4.Moduli.CoulombShear

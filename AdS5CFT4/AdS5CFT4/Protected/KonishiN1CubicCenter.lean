import AdS5CFT4.Protected.KonishiN1CubicWick
import AdS5CFT4.Perturbative.HolomorphicTracelessProjection

/-! The actual cubic polynomial above is the literal superpotential
Tr(Z₀[Z₁,Z₂]), with no color normalization chosen by matching its norm.
Its trace-free projection is identical because all three unit
matrix directions drop out by trace cyclicity. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Perturbative HolomorphicFterm HolomorphicTraceless
open Matrix Finset MvPolynomial
open AdS5CFT4.Protected.Gaussian (inner)
open scoped BigOperators
abbrev Mat(N:ℕ):=Matrix (Fin N) (Fin N) (Poly N)
def letters(N:ℕ)(a:Fin 3):Mat N:=HolomorphicFterm.letter a
def bracket{N:ℕ}(A B:Mat N):Mat N:=A*B-B*A
lemma forward_actual(N:ℕ):Ftrace N=(letters N 0*(letters N 1*letters N 2)).trace:=by
  unfold Ftrace forward word
  simp only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,mul_one]
  apply sum_congr rfl;intro i hi
  rw [Matrix.mul_apply]
  apply sum_congr rfl;intro j hj
  rw [Matrix.mul_apply,mul_sum]
  rfl
lemma reverse_actual(N:ℕ):Rtrace N=(letters N 0*(letters N 2*letters N 1)).trace:=by
  unfold Rtrace reverse word
  simp only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,mul_one]
  apply sum_congr rfl;intro i hi
  rw [Matrix.mul_apply]
  apply sum_congr rfl;intro j hj
  rw [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl;intro k hk
  change X (0,i,j)*(X (1,k,i)*X (2,j,k))=X (0,i,j)*(X (2,j,k)*X (1,k,i))
  ring
theorem cubic_actual(N:ℕ):cubic N=(letters N 0*bracket (letters N 1) (letters N 2)).trace:=by
  unfold cubic bracket
  rw [forward_actual,reverse_actual,mul_sub,trace_sub]
lemma trace_bracket_zero{N:ℕ}(A B:Mat N):(bracket A B).trace=0:=by
  rw [bracket,trace_sub,trace_mul_comm,sub_self]
theorem center_independent(N:ℕ)(A B C:Mat N)(a b c:Poly N):
    ((A-Matrix.scalar _ a)*bracket (B-Matrix.scalar _ b) (C-Matrix.scalar _ c)).trace=(A*bracket B C).trace:=by
  have E:bracket (B-Matrix.scalar _ b) (C-Matrix.scalar _ c)=bracket B C:=by
    unfold bracket
    exact AdS5CFT4.Perturbative.bracket_sub_scalar B C b c (fun _ _=>mul_comm _ _) (fun _ _=>mul_comm _ _) (mul_comm _ _)
  rw [E,sub_mul,trace_sub]
  have J:(Matrix.scalar (Fin N) a*bracket B C).trace=0:=by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.scalar_apply,Matrix.diagonal_mul,←mul_sum]
    change a*(bracket B C).trace=0
    rw [trace_bracket_zero,mul_zero]
  rw [J,sub_zero]
theorem SU_cubic_actual(N:ℕ)[Nonempty (Fin N)]:
    P (F:=Fin 3) (ι:=Fin N) (cubic N)=cubic N:=by
  rw [cubic_actual]
  have E:(P (F:=Fin 3) (ι:=Fin N)) (letters N 0*bracket (letters N 1) (letters N 2)).trace=
      ((letters N 0*bracket (letters N 1) (letters N 2)).map P).trace:=by
    simp only [Matrix.trace,Matrix.diag_apply,map_sum,Matrix.map_apply]
  rw [E]
  unfold bracket letters
  rw [Matrix.map_mul,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,proj_letter,proj_letter,proj_letter]
  · exact center_independent N _ _ _ _ _ _
  all_goals first | exact fun a b=>map_sub _ _ _ | exact map_add _ _ _ | exact map_mul _ _ _ | exact map_zero _
theorem exact_SU_cubic_gram(N:ℕ)[Nonempty (Fin N)]:
    inner (P (F:=Fin 3) (ι:=Fin N) (cubic N)) (P (cubic N))=2*(N:ℂ)*((N:ℂ)^2-1):=by
  rw [SU_cubic_actual,true_cubic_gram]
#print axioms cubic_actual
#print axioms SU_cubic_actual
#print axioms exact_SU_cubic_gram
end AdS5CFT4.Protected.KonishiN1

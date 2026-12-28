import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Basic.Complex.Basic
/-! The first two coefficients of the actual finite determinant,
not an assigned trace-log expansion. Use multiplicativity at t,-t
to read the quadratic coefficient for any size and any complex matrix. -/
noncomputable section
open Matrix Polynomial BigOperators
namespace AdS5CFT4.Moduli.RegulatedW
variable {n:Type*}[Fintype n][DecidableEq n]
def detJet(M:Matrix n n ℂ):ℂ[X]:=(1+(X:ℂ[X]) • M.map C).det
lemma detJet_const(M:Matrix n n ℂ):(detJet M).coeff 0=1:=by
 rw [coeff_zero_eq_eval_zero,detJet,eval_det_add_X_smul,Matrix.det_one,Polynomial.eval_one]
lemma detJet_linear(M:Matrix n n ℂ):(detJet M).coeff 1=M.trace:=
 Matrix.coeff_det_one_add_X_smul_one M
lemma detJet_even_neg(M:Matrix n n ℂ):(detJet (-M)).coeff 2=(detJet M).coeff 2:=by
 simp only [detJet,Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
 apply Finset.sum_congr rfl
 intro s hs
 have H:s.card=2:=(Finset.mem_powersetCard.mp hs).2
 simp [Matrix.submatrix_neg,Matrix.det_neg,Fintype.card_coe,H]
lemma detJet_expand(M:Matrix n n ℂ):
 expand ℂ 2 (detJet M)=(1+(X:ℂ[X])^2 • M.map C).det:=by
 let f:ℂ[X]→+*ℂ[X]:=(expand ℂ 2).toRingHom
 have HE:((1:Matrix n n ℂ[X])+(X:ℂ[X]) • M.map C).map f=
   (1:Matrix n n ℂ[X])+(X:ℂ[X])^2 • M.map C:=by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul]
  change expand ℂ 2 ((1:Matrix n n ℂ[X]) i j) +
    expand ℂ 2 X * expand ℂ 2 (C (M i j)) = _
  rw [expand_X,expand_C]
  by_cases h:i=j <;>simp [Matrix.one_apply,h]
 change f ((1+(X:ℂ[X]) • M.map C).det)=_
 rw [RingHom.map_det]
 exact congrArg Matrix.det HE
lemma detJet_product(M:Matrix n n ℂ):
 detJet M*detJet (-M)=expand ℂ 2 (detJet (-(M*M))) :=by
 rw [detJet_expand]
 unfold detJet
 rw [←Matrix.det_mul]
 apply congrArg Matrix.det
 rw [Matrix.map_neg C (map_neg C) M,smul_neg,←sub_eq_add_neg,add_mul,mul_sub,mul_one,one_mul]
 have H:((X:ℂ[X]) • M.map C)*((X:ℂ[X]) • M.map C)=(X:ℂ[X])^2 • (M*M).map C:=by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two,Matrix.map_mul]
 rw [mul_sub,mul_one,H,Matrix.map_neg C (map_neg C),smul_neg]
 abel
lemma coeff_mul_two(p q:ℂ[X]):(p*q).coeff 2=
 p.coeff 0*q.coeff 2+p.coeff 1*q.coeff 1+p.coeff 2*q.coeff 0:=by
 rw [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map]
 simp only [Finset.sum_map,Function.Embedding.coeFn_mk,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 rfl
theorem detJet_quadratic(M:Matrix n n ℂ):
 2*(detJet M).coeff 2=M.trace^2-(M*M).trace:=by
 have E:=congrArg (fun p:ℂ[X]=>p.coeff 2) (detJet_product M)
 rw [coeff_mul_two,detJet_const,detJet_const,detJet_linear,detJet_linear,Matrix.trace_neg,
   detJet_even_neg,Polynomial.coeff_expand (by norm_num:0<2)] at E
 norm_num at E
 rw [detJet_linear,Matrix.trace_neg] at E
 linear_combination E
#print axioms detJet_product
#print axioms detJet_quadratic
end AdS5CFT4.Moduli.RegulatedW

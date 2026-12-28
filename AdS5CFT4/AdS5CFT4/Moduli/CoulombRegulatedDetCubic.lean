import AdS5CFT4.Moduli.CoulombRegulatedDetJet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! The cubic coefficient of an actual finite determinant at trace zero.
Use three exact factors at the distinct cubic roots of unity, avoiding
an assumed formal logarithm or an ordered-mode diagonalization. -/
noncomputable section
open Matrix Polynomial BigOperators
namespace AdS5CFT4.Moduli.RegulatedW
def cubePhase:ℂ:=(-1+Complex.I*(Real.sqrt 3:ℂ))/2
lemma phase_quadratic:cubePhase^2+cubePhase+1=0:=by
 have H:(Real.sqrt 3:ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(3:ℝ))
 have E:(Complex.I*(Real.sqrt 3:ℂ))^2= -3:=by rw [mul_pow,Complex.I_sq,H];ring
 unfold cubePhase
 linear_combination E/4
lemma phase_cube:cubePhase^3=1:=by linear_combination (cubePhase-1)*phase_quadratic
variable {n:Type*}[Fintype n][DecidableEq n]
lemma detJet_scale(M:Matrix n n ℂ)(a:ℂ)(k:ℕ):
 (detJet (a • M)).coeff k=a^k*(detJet M).coeff k:=by
 simp only [detJet,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro s hs
 have H:s.card=k:=(Finset.mem_powersetCard.mp hs).2
 rw [show (a • M).submatrix (Subtype.val:s→n) (Subtype.val:s→n)=
    a • M.submatrix (Subtype.val:s→n) (Subtype.val:s→n) by rfl,
    Matrix.det_smul,Fintype.card_coe,H]
lemma detJet_expand_three(M:Matrix n n ℂ):
 expand ℂ 3 (detJet M)=(1+(X:ℂ[X])^3 • M.map C).det:=by
 let f:ℂ[X]→+*ℂ[X]:=(expand ℂ 3).toRingHom
 have HE:((1:Matrix n n ℂ[X])+(X:ℂ[X]) • M.map C).map f=
   (1:Matrix n n ℂ[X])+(X:ℂ[X])^3 • M.map C:=by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul]
  change expand ℂ 3 ((1:Matrix n n ℂ[X]) i j) +
    expand ℂ 3 X * expand ℂ 3 (C (M i j)) = _
  rw [expand_X,expand_C]
  by_cases h:i=j <;>simp [Matrix.one_apply,h]
 change f ((1+(X:ℂ[X]) • M.map C).det)=_
 rw [RingHom.map_det]
 exact congrArg Matrix.det HE
lemma map_smul_polynomial(M:Matrix n n ℂ)(a:ℂ):
 (X:ℂ[X]) • (a • M).map C=C a • ((X:ℂ[X]) • M.map C):=by
 apply Matrix.ext;intro i j
 simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
 ring
lemma three_factors(A:Matrix n n ℂ[X])(c d:ℂ[X]):
 (1+A)*(1+c • A)*(1+d • A)=
  1+(1+c+d) • A+(c+d+c*d) • (A*A)+(c*d) • (A*A*A):=by
 simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
 module
lemma detJet_three_product(M:Matrix n n ℂ):
 detJet M*detJet (cubePhase • M)*detJet (cubePhase^2 • M)=expand ℂ 3 (detJet (M*M*M)):=by
 rw [detJet_expand_three]
 unfold detJet
 rw [←Matrix.det_mul,←Matrix.det_mul]
 apply congrArg Matrix.det
 rw [map_smul_polynomial,map_smul_polynomial,three_factors]
 have E1:1+C cubePhase+C (cubePhase^2)=0:=by
  rw [←map_one C,←map_add,←map_add,←map_zero C]
  exact congrArg C (by linear_combination phase_quadratic : 1+cubePhase+cubePhase^2=0)
 have E2:C cubePhase+C (cubePhase^2)+C cubePhase*C (cubePhase^2)=0:=by
  rw [←map_mul,←pow_succ',phase_cube,←map_add,←map_add,←map_zero C]
  exact congrArg C (by linear_combination phase_quadratic : cubePhase+cubePhase^2+1=0)
 have E3:C cubePhase*C (cubePhase^2)=1:=by rw [←map_mul,←pow_succ',phase_cube,map_one]
 rw [E1,E2,E3,zero_smul,zero_smul,one_smul,add_zero,add_zero]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (X:ℂ[X])*(X*X)=X^3 by ring,Matrix.map_mul,Matrix.map_mul]
lemma coeff_mul_three(p q:ℂ[X]):(p*q).coeff 3=
 p.coeff 0*q.coeff 3+p.coeff 1*q.coeff 2+p.coeff 2*q.coeff 1+p.coeff 3*q.coeff 0:=by
 rw [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map]
 simp only [Finset.sum_map,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 rfl
theorem detJet_cubic_tracefree(M:Matrix n n ℂ)(h:M.trace=0):
 3*(detJet M).coeff 3=(M*M*M).trace:=by
 have H:=congrArg (fun P:ℂ[X]=>P.coeff 3) (detJet_three_product M)
 rw [Polynomial.coeff_expand (by norm_num:0<3)] at H
 norm_num at H
 simp only [coeff_mul_three,Polynomial.mul_coeff_one,Polynomial.mul_coeff_zero,
   coeff_mul_two,detJet_const,detJet_linear,Matrix.trace_smul,smul_eq_mul,h,mul_zero,
   add_zero,zero_add,zero_mul,one_mul,mul_one] at H
 simp only [detJet_scale,phase_cube,one_mul] at H
 have E:(cubePhase^2)^3=1:=by calc
  _=(cubePhase^3)^2:=by ring
  _=_:=by rw [phase_cube,one_pow]
 rw [E,one_mul] at H
 linear_combination H
#print axioms detJet_three_product
#print axioms detJet_cubic_tracefree
end AdS5CFT4.Moduli.RegulatedW

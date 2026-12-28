import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Genuine finite four-state resolved source, using the separately
kernel-verified original weak SO(6) scalar D2 and measured Gram
coefficients as explicit historical physical input. Their old
post-reset closure is too broad. All new matrix calculations
are independent, and no eigenvalue or spectral weight is fitted.
Basis A,B,C,E; e=1/N, G divided by N²(N²−1), H=D2^T/(2N).
The pure scalar one-loop closed sector and the no-internal-
contractions O2 singlet source are the established input. -/
noncomputable section
namespace AdS5CFT4.Protected.SingletResolve
open Matrix Finset
open scoped Matrix
abbrev Vec:=Fin 4→ℝ
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ
def H(e:ℝ):Mat:=
 !![9,-2,12*e,10*e;-2,4,-12*e,-10*e;7*e,2*e,12,2;-2*e,-12*e,0,0]
def gram(e:ℝ):Mat:=
 !![1152*e^4-384*e^2+84,1152*e^4-384*e^2+24,-384*e^3+336*e,-384*e^3+216*e;
    1152*e^4-384*e^2+24,1152*e^4-384*e^2+144,-384*e^3+96*e,-384*e^3+336*e;
    -384*e^3+336*e,-384*e^3+96*e,288-192*e^2,288*e^2+48;
    -384*e^3+216*e,-384*e^3+336*e,288*e^2+48,48*e^2+168]
def source:Vec:=![0,0,-1/6,1]
def M(e z:ℝ):Mat:=z•(1:Mat)-H e
def P(u z:ℝ):ℝ:=z^4-25*z^3+(188-160*u)*z^2-(384-1760*u)*z-7680*u
def numerator(u z:ℝ):ℝ:=
 -160*u^2*z-2080*u^2+u*z^3-u*z^2-148*u*z+2592*u-3*z^3+75*z^2-564*z+1152

theorem actual_det(e z:ℝ):(M e z).det=P (e^2) z:=by
 have E:M e z=!![z-9,2,-12*e,-10*e;2,z-4,12*e,10*e;-7*e,-2*e,z-12,-2;2*e,12*e,0,z]:=by
   ext i j;fin_cases i <;>fin_cases j <;>simp [M,H] <;>ring
 rw [E,Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ,P]
 ring

def w(e z:ℝ):Vec:=
 ![8*e*(z-12)*(z-2),-8*e*(z-12)*(z-7),
   -(-400*e^2*z+800*e^2+z^3-25*z^2+188*z-384)/6,
   -80*e^2*z+160*e^2+z^3-25*z^2+188*z-384]

theorem actual_adjugate_column(e z:ℝ):
 M e z *ᵥ w e z=P (e^2) z • source:=by
 ext i
 fin_cases i <;>norm_num [M,H,w,P,source,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;>ring

def resolved(e z:ℝ):Vec:=fun i=>w e z i/P (e^2) z
theorem actual_resolvent(e z:ℝ)(nz:P (e^2) z≠0):
 M e z *ᵥ resolved e z=source:=by
 have R:resolved e z=(P (e^2) z)⁻¹ • w e z:=by
   ext i;simp [resolved,div_eq_mul_inv,mul_comm]
 rw [R,Matrix.mulVec_smul,actual_adjugate_column,smul_smul,inv_mul_cancel₀ nz,one_smul]

theorem unique_resolvent(e z:ℝ)(nz:P (e^2) z≠0)(v:Vec)(h:M e z *ᵥ v=source):
 v=resolved e z:=by
 apply Matrix.mulVec_injective_of_det_ne_zero (M:=M e z) (by simpa [actual_det] using nz)
 rw [h,actual_resolvent e z nz]

def metric(e:ℝ)(a b:Vec):ℝ:=dotProduct a (gram e *ᵥ b)
theorem normalization(e:ℝ):metric e source source=160-160*e^2/3:=by
 norm_num [metric,gram,source,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
 ring
theorem source_adjugate(e z:ℝ):metric e source (w e z)= -(160/3)*numerator (e^2) z:=by
 norm_num [metric,gram,source,w,numerator,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
 ring
theorem normalized_stieltjes(e z:ℝ)(nz:P (e^2) z≠0)(he:e^2≠3):
 metric e source (resolved e z)/metric e source source=
 numerator (e^2) z/((e^2-3)*P (e^2) z):=by
 have E:metric e source (resolved e z)=metric e source (w e z)/P (e^2) z:=by
   simp only [metric,Matrix.mulVec,dotProduct,resolved,Fin.sum_univ_four]
   ring
 rw [E,source_adjugate,normalization]
 field_simp [nz,sub_ne_zero.mpr he]
 ring

#print axioms actual_det
#print axioms actual_resolvent
#print axioms unique_resolvent
#print axioms normalized_stieltjes
end AdS5CFT4.Protected.SingletResolve

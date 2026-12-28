import AdS5CFT4.Protected.RoundFiveCartesian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Actual internal Plücker chart and Lorentz spinor chart needed to
turn the rank-one analytic-superpropagator coefficient into the
standard SO(6) hook and conformal vector tensor; the factor 1/2
in the projected norm is not chosen by bulk comparison. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open RoundFive
abbrev Chart:=Matrix (Fin 2) (Fin 2) ℂ
def pack (a b c d e f:ℂ):Six:=![a+b/2,Complex.I*(a-b/2),Complex.I*(c+d/2),-(c-d/2),e+f/2,Complex.I*(e-f/2)]
lemma pack_dot (a b c d e f A B C D E F:ℂ):
 scalar (pack a b c d e f) (pack A B C D E F)=a*B+b*A-c*D-d*C+e*F+f*E:=by
 unfold pack scalar
 simp [Fin.sum_univ_succ]
 ring_nf
 simp only [Complex.I_sq]
 ring
def Y(y:Chart):Six:=pack 1 y.det (y 0 0) (y 1 1) (y 0 1) (y 1 0)
def T(y:Chart):Six:=pack 0 (y 1 1) 1 0 0 0
theorem Y_pair(y w:Chart):scalar (Y y) (Y w)=(y-w).det:=by
 rw [Y,Y,pack_dot,Matrix.det_fin_two,Matrix.det_fin_two,Matrix.det_fin_two]
 simp [Matrix.sub_apply] <;>ring
lemma Y_null(y:Chart):scalar (Y y) (Y y)=0:=by rw [Y_pair,sub_self,Matrix.det_zero]
theorem T_pair(y w:Chart):scalar (T y) (Y w)=(y-w) 1 1:=by
 rw [T,Y,pack_dot];simp [Matrix.sub_apply] <;>ring
theorem Y_T_pair(y w:Chart):scalar (Y y) (T w)= -(y-w) 1 1:=by rw [Y,T,pack_dot];simp [Matrix.sub_apply] <;>ring
theorem T_T_pair(y w:Chart):scalar (T y) (T w)=0:=by rw [T,T,pack_dot];ring
theorem Y_shift(y:Chart)(s:ℂ):
 Y (y+Matrix.single 0 0 s)=Y y+s • T y:=by
 ext i;fin_cases i <;>simp [Y,T,pack,Matrix.det_fin_two,Matrix.add_apply,Matrix.single_apply,Pi.smul_apply,smul_eq_mul] <;>ring
def hook(p:ℕ)(y w:Chart):ℂ:=scalar (Y y) (Y w)^(p-2)*
 (scalar (Y y) (Y w)*scalar (T y) (T w)-scalar (Y y) (T w)*scalar (T y) (Y w))
theorem true_hook(p:ℕ)(y w:Chart):
 hook p y w=(y-w).det^(p-2)*((y-w) 1 1)^2:=by rw [hook,Y_pair,T_T_pair,T_pair,Y_T_pair];ring
abbrev LV:=Fin 4→ℂ
def Ldot(x y:LV):ℂ:=∑i,x i*y i
def Lvec(x:Chart):LV:=![(x 0 0+x 1 1)/2,Complex.I*(x 0 0-x 1 1)/2,
  Complex.I*(x 0 1+x 1 0)/2,-(x 0 1-x 1 0)/2]
def ell:LV:=![1,Complex.I,0,0]
theorem Lsq(x:Chart):Ldot (Lvec x) (Lvec x)=x.det:=by
 unfold Ldot Lvec;rw [Matrix.det_fin_two]
 simp [Fin.sum_univ_four];ring_nf;simp only [Complex.I_sq];ring
theorem Lpolar(x:Chart):Ldot ell (Lvec x)=x 1 1:=by
 unfold Ldot ell Lvec;simp [Fin.sum_univ_four];ring_nf;simp only [Complex.I_sq];ring
theorem ell_null:Ldot ell ell=0:=by norm_num [Ldot,ell,Fin.sum_univ_four,Complex.I_mul_I]
def vectorTensor(x:Chart):ℂ:=Ldot ell ell-2*(Ldot ell (Lvec x))^2/Ldot (Lvec x) (Lvec x)
theorem true_vector_tensor(x:Chart):vectorTensor x= -2*(x 1 1)^2/x.det:=by
 rw [vectorTensor,ell_null,Lpolar,Lsq,zero_sub];ring
/-- The product of actual Lorentz and R-polarization structures
equals the signed projected analytic component. This gives the
factor (p²−1)/2 in the canonical invariant norm. -/
theorem invariant_norm{p:ℕ}(hp:2≤p)(x y w:Chart)(hx:x.det≠0)(hy:(y-w).det≠0):
 -((p:ℂ)^2-1)*(x 1 1/x.det)^2*((y-w) 1 1/(y-w).det)^2*((y-w).det/x.det)^p=
 ((p:ℂ)^2-1)/2*vectorTensor x*hook p y w/(x.det)^(p+1):=by
 rw [true_vector_tensor,true_hook]
 simp only [div_pow]
 have E:(y-w).det^p=(y-w).det^(p-2)*(y-w).det^2:=by nth_rw 1 [show p=(p-2)+2 by omega];rw [pow_add]
 rw [E,pow_succ x.det p]
 -- Preserve the natural exponent and cancel only nonsingular bodies.
 field_simp [hx,hy] <;>ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.Y_shift
#print axioms AdS5CFT4.Protected.Analytic.invariant_norm
